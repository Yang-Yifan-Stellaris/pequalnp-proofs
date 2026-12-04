import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_306

abbrev V := Fin 25

def yes (i j : V) : Bool :=
  decide (i ≠ j ∧ (i.val + 1) % 25 ≠ j.val ∧ (j.val + 1) % 25 ≠ i.val)

def no (i j : V) : Bool :=
  decide (i ≠ j ∧ (i.val / 5 ≠ j.val / 5 ∨
    ((i.val + 1) % 5 ≠ j.val % 5 ∧ (j.val + 1) % 5 ≠ i.val % 5)))

def block (i : V) : Fin 5 := ⟨i.val / 5, by omega⟩

def rot (i : V) : V := ⟨i.val / 5 * 5 + (i.val + 1) % 5, by omega⟩

def m (i j : V) : ℚ :=
  (if i = j then 1 else if i.val / 5 ≠ j.val / 5 then 29 / 65
    else if no i j = true then 8 / 13 else 0) / 25

def clique (g : V → V → Bool) : Prop :=
  ∃ s : Finset V, s.card = 11 ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i j = true

def spanning (g : V → V → Bool) : Prop :=
  ∃ b : V → Fin 5,
    (∀ t : Fin 5, (Finset.univ.filter (fun i : V => b i = t)).card = 5) ∧
    ∀ i j : V, b i ≠ b j → g i j = true

theorem clique_yes : clique yes := by
  refine ⟨{0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20}, ?_⟩
  decide +kernel

theorem rot_inj : Function.Injective rot := by
  unfold Function.Injective
  decide +kernel

theorem rot_block : ∀ i, block (rot i) = block i := by decide +kernel

theorem rot_nonedge : ∀ i, i ≠ rot i ∧ no i (rot i) = false := by decide +kernel

theorem block_count : ∀ t : Fin 5, (Finset.univ.filter (fun i : V => block i = t)).card = 5 := by
  decide +kernel

theorem clique_no : ¬ clique no := by
  rintro ⟨s, hs, h⟩
  have each (t : Fin 5) : (s.filter (fun i => block i = t)).card ≤ 2 := by
    let f := s.filter (fun i => block i = t)
    have hd : Disjoint f (f.image rot) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
      have e := h i (Finset.mem_filter.mp hi).1 (rot i) (Finset.mem_filter.mp hj).1 (rot_nonedge i).1
      simp [rot_nonedge i |>.2] at e
    have hh : f ∪ f.image rot ⊆ Finset.univ.filter (fun i : V => block i = t) := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hi with hi' | hi'
      · exact (Finset.mem_filter.mp hi').2
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi'
        exact (rot_block j).trans (Finset.mem_filter.mp hj).2
    have hb := Finset.card_le_card hh
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ rot_inj, block_count] at hb
    change f.card ≤ 2
    omega
  have ht : s.card = ∑ t : Fin 5, (s.filter (fun i => block i = t)).card := by
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hc := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun t _ => each t)
  rw [← ht] at hc
  norm_num at hc
  omega

theorem spanning_no : spanning no := by
  refine ⟨block, block_count, ?_⟩
  decide +kernel

theorem yes_consecutive : ∀ i : Fin 24, yes i.castSucc i.succ = false := by decide +kernel

theorem spanning_yes : ¬ spanning yes := by
  rintro ⟨b, hb, he⟩
  have adj (i : Fin 24) : b i.castSucc = b i.succ := by
    by_contra h
    have := he i.castSucc i.succ h
    rw [yes_consecutive] at this
    contradiction
  have same (i : V) : b i = b 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i hi => exact (adj i).symm.trans hi
  have := hb (b 0)
  simp [same] at this

def centered (i k : V) : ℚ :=
  if block i = block k then (if i = k then 3 else 0) + (if no i k then 2 else 0) - 7 / 5
  else 0

theorem symm_m : ∀ i j, m i j = m j i := by decide +kernel

theorem support_m : ∀ i j, i ≠ j → no i j = false → m i j = 0 := by decide +kernel

theorem trace_m : ∑ i : V, m i i = 1 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem total_m : ∑ i : V, ∑ j : V, m i j = 145 / 13 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
theorem gram_m : ∀ i j, m i j = (∑ k : V, centered i k * centered j k) / 325 + 29 / 1625 := by
  decide +kernel

theorem psd_m (z : V → ℚ) : 0 ≤ ∑ i : V, ∑ j : V, z i * m i j * z j := by
  have one (i j : V) : z i * m i j * z j =
      (∑ k : V, (z i * centered i k) * (z j * centered j k)) / 325 + (z i * z j) * (29 / 1625) := by
    rw [gram_m]
    have h : (∑ k : V, (z i * centered i k) * (z j * centered j k)) =
        (∑ k : V, centered i k * centered j k) * (z i * z j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h]
    ring
  simp_rw [one, Finset.sum_add_distrib]
  have hquad : (∑ i : V, ∑ j : V, (∑ k : V, (z i * centered i k) * (z j * centered j k)) / 325) =
      (∑ k : V, (∑ i : V, z i * centered i k) ^ 2) / 325 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    congr 1
    calc
      _ = ∑ i : V, ∑ k : V, ∑ j : V, (z i * centered i k) * (z j * centered j k) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : V, ∑ i : V, ∑ j : V, (z i * centered i k) * (z j * centered j k) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => by rw [pow_two, Finset.sum_mul_sum]
  have hconst : (∑ i : V, ∑ j : V, (z i * z j) * ((29 : ℚ) / 1625)) =
      (∑ i : V, z i) ^ 2 * (29 / 1625) := by
    simp only [← Finset.sum_mul, pow_two, Finset.sum_mul_sum]
  rw [hquad, hconst]
  exact add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
    (mul_nonneg (sq_nonneg _) (by norm_num))

abbrev Perm := Equiv.Perm V

def mass (p : Perm → Bool) : ℕ :=
  (Finset.univ.filter (fun e : Perm => p e = true)).card

theorem exists_perm {n : ℕ} (x y : Fin n → V) (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ e : Perm, ∀ i, e (x i) = y i := by
  classical
  let f := (Equiv.ofInjective x hx).symm.trans (Equiv.ofInjective y hy)
  refine ⟨f.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem f _ ⟨i, rfl⟩]
  change y ((Equiv.ofInjective x hx).symm ⟨x i, ⟨i, rfl⟩⟩) = y i
  congr 1
  exact (Equiv.ofInjective x hx).symm_apply_apply i

theorem fiber_card {n : ℕ} (x y : Fin n → V) (hx : Function.Injective x) (hy : Function.Injective y) :
    (Finset.univ.filter (fun e : Perm => (fun i => e (x i)) = y)).card =
    (Finset.univ.filter (fun e : Perm => (fun i => e (x i)) = x)).card := by
  classical
  obtain ⟨d, hd⟩ := exists_perm x y hx hy
  refine Finset.card_bij' (fun e _ => e.trans d.symm) (fun e _ => e.trans d) ?_ ?_ ?_ ?_
  · intro e he
    have hh := Finset.mem_filter.mp he |>.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => ?_⟩
    change d.symm (e (x i)) = x i
    rw [congrFun hh i, ← hd i, d.symm_apply_apply]
  · intro e he
    have hh := Finset.mem_filter.mp he |>.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => ?_⟩
    change d (e (x i)) = y i
    rw [congrFun hh i, hd]
  · intro e _
    apply Equiv.ext
    intro i
    exact d.apply_symm_apply (e i)
  · intro e _
    apply Equiv.ext
    intro i
    exact d.symm_apply_apply (e i)

noncomputable def images {n : ℕ} (p : (Fin n → V) → Bool) : Finset (Fin n → V) := by
  classical
  exact Finset.univ.filter (fun y => Function.Injective y ∧ p y = true)

theorem mem_images {n : ℕ} (p : (Fin n → V) → Bool) (y : Fin n → V) :
    y ∈ images p ↔ Function.Injective y ∧ p y = true := by
  classical
  simp [images]

theorem image_mass {n : ℕ} (x : Fin n → V) (hx : Function.Injective x) (p : (Fin n → V) → Bool) :
    mass (fun e => p (fun i => e (x i))) =
      (images p).card * (Finset.univ.filter (fun e : Perm => (fun i => e (x i)) = x)).card := by
  classical
  let f (e : Perm) (i : Fin n) := e (x i)
  have hs : Finset.univ.filter (fun e : Perm => p (f e) = true) =
      Finset.univ.filter (fun e : Perm => f e ∈ images p) := by
    ext e
    simp [mem_images, show Function.Injective (f e) from e.injective.comp hx]
  unfold mass
  change (Finset.univ.filter (fun e : Perm => p (f e) = true)).card = _
  rw [hs, ← Finset.sum_card_fiberwise_eq_card_filter Finset.univ (images p) f]
  calc
    _ = ∑ y ∈ images p, (Finset.univ.filter (fun e : Perm => f e = x)).card := by
      apply Finset.sum_congr rfl
      intro y hy
      exact fiber_card x y hx ((mem_images p y).mp hy).1
    _ = _ := by simp [f]

def bad (g : V → V → Bool) (i j : V) : Bool := (i != j) && !g i j

def arcs (g : V → V → Bool) : Finset (V × V) :=
  Finset.univ.filter (fun a => bad g a.1 a.2 = true)

def joined (g : V → V → Bool) : Finset ((V × V) × (V × V)) :=
  ((arcs g).product (arcs g)).filter (fun a => a.1.1 = a.2.1 ∧ a.1.2 ≠ a.2.2)

def separated (g : V → V → Bool) : Finset ((V × V) × (V × V)) :=
  ((arcs g).product (arcs g)).filter (fun a =>
    a.1.1 ≠ a.2.1 ∧ a.1.1 ≠ a.2.2 ∧ a.1.2 ≠ a.2.1 ∧ a.1.2 ≠ a.2.2)

theorem bad_ne {g : V → V → Bool} {i j : V} (h : bad g i j = true) : i ≠ j := by
  exact (show i ≠ j ∧ g i j = false from by simpa [bad] using h).1

theorem two_inj {a b : V} (hab : a ≠ b) : Function.Injective ![a,b] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem three_inj {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a,b,c] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem four_inj {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a,b,c,d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem card_two (g : V → V → Bool) :
    (images (fun y : Fin 2 → V => bad g (y 0) (y 1))).card = (arcs g).card := by
  refine Finset.card_bij' (fun y _ => (y 0, y 1)) (fun a _ => ![a.1,a.2]) ?_ ?_ ?_ ?_
  · intro y hy
    simpa [arcs] using (mem_images _ y |>.mp hy).2
  · intro a ha
    have h : bad g a.1 a.2 = true := by simpa [arcs] using ha
    exact (mem_images _ _).mpr ⟨two_inj (bad_ne h), h⟩
  · intro y _
    funext i
    fin_cases i <;> rfl
  · intro a _
    rfl

set_option maxRecDepth 4000 in
theorem card_three (g : V → V → Bool) :
    (images (fun y : Fin 3 → V => bad g (y 0) (y 1) && bad g (y 0) (y 2))).card = (joined g).card := by
  refine Finset.card_bij' (fun y _ => ((y 0, y 1), (y 0, y 2)))
    (fun a _ => ![a.1.1,a.1.2,a.2.2]) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hi, hh⟩ := (mem_images _ y).mp hy
    have h12 : y 1 ≠ y 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hi h)
    simpa [joined, arcs, h12] using hh
  · intro a ha
    rcases a with ⟨⟨i,j⟩,⟨k,l⟩⟩
    simp [joined, arcs] at ha
    obtain ⟨⟨hij,hkl⟩,hik,hjl⟩ := ha
    subst k
    refine (mem_images _ ![i,j,l]).mpr ⟨three_inj (bad_ne hij) (bad_ne hkl) hjl, ?_⟩
    change (bad g i j && bad g i l) = true
    simp [hij, hkl]
  · intro y _
    funext i
    fin_cases i <;> rfl
  · intro a ha
    rcases a with ⟨⟨i,j⟩,⟨k,l⟩⟩
    simp [joined, arcs] at ha
    obtain ⟨_,hik,_⟩ := ha
    subst k
    rfl

set_option maxRecDepth 4000 in
theorem card_four (g : V → V → Bool) :
    (images (fun y : Fin 4 → V => bad g (y 0) (y 1) && bad g (y 2) (y 3))).card = (separated g).card := by
  refine Finset.card_bij' (fun y _ => ((y 0, y 1), (y 2, y 3)))
    (fun a _ => ![a.1.1,a.1.2,a.2.1,a.2.2]) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hi, hh⟩ := (mem_images _ y).mp hy
    have hn {i j} (h : i ≠ j) : y i ≠ y j := fun h' => h (hi h')
    have h02 := hn (by decide : (0 : Fin 4) ≠ 2)
    have h03 := hn (by decide : (0 : Fin 4) ≠ 3)
    have h12 := hn (by decide : (1 : Fin 4) ≠ 2)
    have h13 := hn (by decide : (1 : Fin 4) ≠ 3)
    simpa [separated, arcs, h02, h03, h12, h13] using hh
  · intro a ha
    rcases a with ⟨⟨i,j⟩,⟨k,l⟩⟩
    simp [separated, arcs] at ha
    obtain ⟨⟨hij,hkl⟩,hik,hil,hjk,hjl⟩ := ha
    refine (mem_images _ ![i,j,k,l]).mpr ⟨four_inj (bad_ne hij) hik hil hjk hjl (bad_ne hkl), ?_⟩
    change (bad g i j && bad g k l) = true
    simp [hij, hkl]
  · intro y _
    funext i
    fin_cases i <;> rfl
  · intro a _
    rfl

theorem eq_arcs : (arcs yes).card = (arcs no).card := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem eq_joined : (joined yes).card = (joined no).card := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem eq_separated : (separated yes).card = (separated no).card := by decide +kernel

theorem bad_symm_yes : ∀ i j, bad yes i j = bad yes j i := by decide +kernel

theorem bad_symm_no : ∀ i j, bad no i j = bad no j i := by decide +kernel

theorem bad_self (g : V → V → Bool) (i : V) : bad g i i = false := by simp [bad]

theorem bad_one (i j : V) : mass (fun e => bad yes (e i) (e j)) = mass (fun e => bad no (e i) (e j)) := by
  by_cases h : i = j
  · subst j
    simp only [bad_self]
  · have a := image_mass ![i,j] (two_inj h) (fun y => bad yes (y 0) (y 1))
    have b := image_mass ![i,j] (two_inj h) (fun y => bad no (y 0) (y 1))
    rw [card_two, eq_arcs] at a
    rw [card_two] at b
    exact a.trans b.symm

theorem bad_joined (i j k : V) (hij : i ≠ j) (hik : i ≠ k) :
    mass (fun e => bad yes (e i) (e j) && bad yes (e i) (e k)) =
      mass (fun e => bad no (e i) (e j) && bad no (e i) (e k)) := by
  by_cases h : j = k
  · subst k
    simpa only [Bool.and_self] using bad_one i j
  · have a := image_mass ![i,j,k] (three_inj hij hik h)
      (fun y => bad yes (y 0) (y 1) && bad yes (y 0) (y 2))
    have b := image_mass ![i,j,k] (three_inj hij hik h)
      (fun y => bad no (y 0) (y 1) && bad no (y 0) (y 2))
    rw [card_three, eq_joined] at a
    rw [card_three] at b
    exact a.trans b.symm

theorem bad_and (i j k l : V) :
    mass (fun e => bad yes (e i) (e j) && bad yes (e k) (e l)) =
      mass (fun e => bad no (e i) (e j) && bad no (e k) (e l)) := by
  by_cases hij : i = j
  · subst j
    simp only [bad_self, Bool.false_and]
  by_cases hkl : k = l
  · subst l
    simp only [bad_self, Bool.and_false]
  by_cases hik : i = k
  · subst k
    exact bad_joined i j l hij hkl
  by_cases hil : i = l
  · subst l
    conv_lhs => enter [1, e, 2]; rw [bad_symm_yes]
    conv_rhs => enter [1, e, 2]; rw [bad_symm_no]
    exact bad_joined i j k hij (Ne.symm hkl)
  by_cases hjk : j = k
  · subst k
    conv_lhs => enter [1, e, 1]; rw [bad_symm_yes]
    conv_rhs => enter [1, e, 1]; rw [bad_symm_no]
    exact bad_joined j i l (Ne.symm hij) hkl
  by_cases hjl : j = l
  · subst l
    conv_lhs => enter [1, e]; rw [bad_symm_yes (e i) (e j), bad_symm_yes (e k) (e j)]
    conv_rhs => enter [1, e]; rw [bad_symm_no (e i) (e j), bad_symm_no (e k) (e j)]
    exact bad_joined j i k (Ne.symm hij) (Ne.symm hkl)
  have h := four_inj hij hik hil hjk hjl hkl
  have a := image_mass ![i,j,k,l] h (fun y => bad yes (y 0) (y 1) && bad yes (y 2) (y 3))
  have b := image_mass ![i,j,k,l] h (fun y => bad no (y 0) (y 1) && bad no (y 2) (y 3))
  rw [card_four, eq_separated] at a
  rw [card_four] at b
  exact a.trans b.symm

theorem mass_add (p q : Perm → Bool) :
    mass (fun e => p e || q e) + mass (fun e => p e && q e) = mass p + mass q := by
  classical
  let s := Finset.univ.filter (fun e => p e = true)
  let t := Finset.univ.filter (fun e => q e = true)
  have hu : Finset.univ.filter (fun e => (p e || q e) = true) = s ∪ t := by
    ext e
    simp [s, t]
  have hi : Finset.univ.filter (fun e => (p e && q e) = true) = s ∩ t := by
    ext e
    simp [s, t]
  unfold mass
  rw [hu, hi]
  exact Finset.card_union_add_card_inter s t

theorem mass_compl (p : Perm → Bool) :
    mass (fun e => !p e) + mass p = mass (fun _ => true) := by
  have h := mass_add p (fun e => !p e)
  have hu : (fun e => p e || !p e) = fun _ => true := by funext e; cases p e <;> rfl
  have hi : (fun e => p e && !p e) = fun _ => false := by funext e; cases p e <;> rfl
  have he : mass (fun _ => false) = 0 := by simp [mass]
  rw [hu, hi, he] at h
  omega

theorem good_at (g : V → V → Bool) {a b : V} (h : a ≠ b) : g a b = !bad g a b := by
  simp [bad, h]

theorem good_one (i j : V) : mass (fun e => yes (e i) (e j)) = mass (fun e => no (e i) (e j)) := by
  by_cases h : i = j
  · subst j
    simp [yes, no]
  have a := mass_compl (fun e => bad yes (e i) (e j))
  have b := mass_compl (fun e => bad no (e i) (e j))
  rw [show (fun e : Perm => yes (e i) (e j)) = (fun e => !bad yes (e i) (e j)) from
    funext (fun e => good_at yes (e.injective.ne h))]
  rw [show (fun e : Perm => no (e i) (e j)) = (fun e => !bad no (e i) (e j)) from
    funext (fun e => good_at no (e.injective.ne h))]
  have c := bad_one i j
  omega

theorem good_and (i j k l : V) :
    mass (fun e => yes (e i) (e j) && yes (e k) (e l)) =
      mass (fun e => no (e i) (e j) && no (e k) (e l)) := by
  by_cases h : i = j
  · subst j
    simp [yes, no]
  by_cases h' : k = l
  · subst l
    simp [yes, no]
  have rewrite_good (g : V → V → Bool) (e : Perm) :
      (g (e i) (e j) && g (e k) (e l)) = !(bad g (e i) (e j) || bad g (e k) (e l)) := by
    rw [good_at g (e.injective.ne h), good_at g (e.injective.ne h')]
    cases bad g (e i) (e j) <;> cases bad g (e k) (e l) <;> rfl
  rw [show (fun e : Perm => yes (e i) (e j) && yes (e k) (e l)) = _ from funext (rewrite_good yes)]
  rw [show (fun e : Perm => no (e i) (e j) && no (e k) (e l)) = _ from funext (rewrite_good no)]
  have eq1 := bad_one i j
  have eq2 := bad_one k l
  have eq3 := bad_and i j k l
  have s1 := mass_add (fun e => bad yes (e i) (e j)) (fun e => bad yes (e k) (e l))
  have s2 := mass_add (fun e => bad no (e i) (e j)) (fun e => bad no (e k) (e l))
  have c1 := mass_compl (fun e => bad yes (e i) (e j) || bad yes (e k) (e l))
  have c2 := mass_compl (fun e => bad no (e i) (e j) || bad no (e k) (e l))
  omega

theorem good_or (i j k l : V) :
    mass (fun e => yes (e i) (e j) || yes (e k) (e l)) =
      mass (fun e => no (e i) (e j) || no (e k) (e l)) := by
  have h1 := good_one i j
  have h2 := good_one k l
  have h3 := good_and i j k l
  have a := mass_add (fun e => yes (e i) (e j)) (fun e => yes (e k) (e l))
  have b := mass_add (fun e => no (e i) (e j)) (fun e => no (e k) (e l))
  omega

end PEqualNP.Outside.L_clb_306

theorem PEqualNP.Outside.L_clb_306 :
  let yes := fun (i j : Fin 25) =>
    decide (i ≠ j ∧ (i.val + 1) % 25 ≠ j.val ∧ (j.val + 1) % 25 ≠ i.val)
  let no := fun (i j : Fin 25) =>
    decide (i ≠ j ∧ (i.val / 5 ≠ j.val / 5 ∨
      ((i.val + 1) % 5 ≠ j.val % 5 ∧ (j.val + 1) % 5 ≠ i.val % 5)))
  let clique := fun (g : Fin 25 → Fin 25 → Bool) =>
    ∃ s : Finset (Fin 25), s.card = 11 ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i j = true
  let spanning := fun (g : Fin 25 → Fin 25 → Bool) =>
    ∃ b : Fin 25 → Fin 5,
      (∀ t : Fin 5, (Finset.univ.filter (fun i : Fin 25 => b i = t)).card = 5) ∧
      ∀ i j : Fin 25, b i ≠ b j → g i j = true
  let mass := fun (p : Equiv.Perm (Fin 25) → Bool) =>
    (Finset.univ.filter (fun e : Equiv.Perm (Fin 25) => p e = true)).card
  let m := fun (i j : Fin 25) =>
    ((if i = j then 1 else if i.val / 5 ≠ j.val / 5 then 29 / 65
      else if no i j = true then 8 / 13 else 0) : ℚ) / 25
  clique yes ∧ ¬ clique no ∧ spanning no ∧ ¬ spanning yes ∧
    (∀ i j k l : Fin 25,
      mass (fun e => yes (e i) (e j)) = mass (fun e => no (e i) (e j)) ∧
      mass (fun e => yes (e i) (e j) && yes (e k) (e l)) =
        mass (fun e => no (e i) (e j) && no (e k) (e l)) ∧
      mass (fun e => yes (e i) (e j) || yes (e k) (e l)) =
        mass (fun e => no (e i) (e j) || no (e k) (e l))) ∧
    (∀ i j : Fin 25, m i j = m j i) ∧
    (∀ i j : Fin 25, i ≠ j → no i j = false → m i j = 0) ∧
    Finset.univ.sum (fun i : Fin 25 => m i i) = 1 ∧
    Finset.univ.sum (fun i : Fin 25 => Finset.univ.sum (fun j : Fin 25 => m i j)) = 145 / 13 ∧
    (∀ z : Fin 25 → ℚ, 0 ≤ Finset.univ.sum (fun i : Fin 25 =>
      Finset.univ.sum (fun j : Fin 25 => z i * m i j * z j))) := by
  open PEqualNP.Outside.L_clb_306 in
  exact ⟨clique_yes, clique_no, spanning_no, spanning_yes,
    fun i j k l => ⟨good_one i j, good_and i j k l, good_or i j k l⟩,
    symm_m, support_m, trace_m, total_m, psd_m⟩
