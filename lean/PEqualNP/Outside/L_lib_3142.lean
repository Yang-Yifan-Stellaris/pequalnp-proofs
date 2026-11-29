import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3142_aux.Signed

open Finset

variable {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]

def Link (a b : L → V) (T : Finset L) (v w : V) : Prop :=
  ∃ l ∈ T, a l = v ∧ b l = w

def Reach (a b : L → V) (T : Finset L) : V → V → Prop := Relation.EqvGen (Link a b T)

theorem reach_link (a b : L → V) (T : Finset L) (l : L) (hl : l ∈ T) :
    Reach a b T (a l) (b l) :=
  Relation.EqvGen.rel _ _ ⟨l, hl, rfl, rfl⟩

noncomputable def component (a b : L → V) (T : Finset L) (v : V) : Finset V := by
  classical
  exact univ.filter (Reach a b T v)

theorem mem_component (a b : L → V) (T : Finset L) (v w : V) :
    w ∈ component a b T v ↔ Reach a b T v w := by
  classical
  simp [component]

theorem component_nonempty (a b : L → V) (T : Finset L) (v : V) :
    (component a b T v).Nonempty := ⟨v, (mem_component a b T v v).2 (.refl _)⟩

theorem component_stable (a b : L → V) (T : Finset L) (v : V)
    {p q : V} (close : Reach a b T p q) :
    p ∈ component a b T v ↔ q ∈ component a b T v := by
  simp only [mem_component]
  exact ⟨fun h => .trans _ _ _ h close, fun h => .trans _ _ _ h (.symm _ _ close)⟩

theorem component_eq (a b : L → V) (T : Finset L) {p q : V} (close : Reach a b T p q) :
    component a b T p = component a b T q := by
  ext v
  simp only [mem_component]
  exact ⟨fun h => .trans _ _ _ (.symm _ _ close) h, fun h => .trans _ _ _ close h⟩

theorem path_preserves_membership (a b : L → V) (T : Finset L) (W : Finset V)
    (edges : ∀ l ∈ T, a l ∈ W ↔ b l ∈ W) {p q : V} (reach : Reach a b T p q) :
    p ∈ W ↔ q ∈ W := by
  induction reach with
  | rel x y r =>
    obtain ⟨l, hl, rfl, rfl⟩ := r
    exact edges l hl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem cut_crosses (a b : L → V) (T : Finset L) (W : Finset V)
    {p q : V} (reach : Reach a b T p q) (hp : p ∈ W) (hq : q ∉ W) :
    ∃ l ∈ T, (a l ∈ W ∧ b l ∉ W) ∨ (b l ∈ W ∧ a l ∉ W) := by
  classical
  by_contra missing
  have stable : ∀ l ∈ T, a l ∈ W ↔ b l ∈ W := by
    intro l hl
    constructor
    · intro aa
      by_contra bb
      exact missing ⟨l, hl, Or.inl ⟨aa,bb⟩⟩
    · intro bb
      by_contra aa
      exact missing ⟨l, hl, Or.inr ⟨bb,aa⟩⟩
  exact hq ((path_preserves_membership a b T W stable reach).1 hp)

noncomputable def inside (a b : L → V) (T : Finset L) (W : Finset V) : Finset L := by
  classical
  exact T.filter fun l => a l ∈ W ∧ b l ∈ W

theorem mem_inside (a b : L → V) (T : Finset L) (W : Finset V) (l : L) :
    l ∈ inside a b T W ↔ l ∈ T ∧ a l ∈ W ∧ b l ∈ W := by
  classical
  simp [inside]

theorem component_card_le (a b : L → V) (T : Finset L) (root : V) :
    let C := component a b T root
    C.card ≤ (inside a b T C).card + 1 := by
  classical
  let C := component a b T root
  let valid := fun p : Finset V × Finset L =>
    p.1 ⊆ C ∧ p.2 ⊆ T ∧ p.1.Nonempty ∧ p.2 ⊆ inside a b T p.1 ∧ p.1.card = p.2.card + 1
  let available := univ.filter valid
  have rootHas : root ∈ C := (mem_component a b T root root).2 (.refl _)
  have initial : ({root}, (∅ : Finset L)) ∈ available := by
    simp [available, valid, rootHas]
  obtain ⟨⟨W, K⟩, member, maximum⟩ := available.exists_max_image (fun p => p.1.card) ⟨_, initial⟩
  have vW : valid (W,K) := (mem_filter.1 member).2
  obtain ⟨sub, subK, inhabited, built, count⟩ := vW
  have full : W = C := by
    by_contra no
    obtain ⟨w, hw, missing⟩ := not_subset.1 (fun opposite : C ⊆ W => no (Subset.antisymm sub opposite))
    obtain ⟨p, hp⟩ := inhabited
    have left := (mem_component a b T root p).1 (sub hp)
    have right := (mem_component a b T root w).1 hw
    have join : Reach a b T p w := .trans _ _ _ (.symm _ _ left) right
    obtain ⟨l, hl, crossing⟩ := cut_crosses a b T W join hp missing
    have stable := component_stable a b T root (reach_link a b T l hl)
    have extend : ∃ q ∈ C, q ∉ W ∧ l ∉ K ∧ a l ∈ insert q W ∧ b l ∈ insert q W := by
      rcases crossing with ⟨hit, miss⟩ | ⟨hit, miss⟩
      · refine ⟨b l, stable.1 (sub hit), miss, ?_, mem_insert_of_mem hit, mem_insert_self _ _⟩
        intro later
        exact miss ((mem_inside a b T W l).1 (built later)).2.2
      · refine ⟨a l, stable.2 (sub hit), miss, ?_, mem_insert_self _ _, mem_insert_of_mem hit⟩
        intro later
        exact miss ((mem_inside a b T W l).1 (built later)).2.1
    obtain ⟨q, hq, fresh, freshL, endA, endB⟩ := extend
    have larger : (insert q W, insert l K) ∈ available := by
      apply mem_filter.2
      refine ⟨mem_univ _, insert_subset hq sub, insert_subset hl subK, ⟨q, mem_insert_self _ _⟩, ?_, ?_⟩
      · intro z hz
        rcases mem_insert.1 hz with rfl | old
        · exact (mem_inside a b T _ _).2 ⟨hl, endA, endB⟩
        · obtain ⟨oldL, oldA, oldB⟩ := (mem_inside a b T W z).1 (built old)
          exact (mem_inside a b T _ _).2 ⟨oldL, mem_insert_of_mem oldA, mem_insert_of_mem oldB⟩
      · simp [card_insert_of_notMem, fresh, freshL, count]
    have contradict := maximum _ larger
    change (insert q W).card ≤ W.card at contradict
    rw [card_insert_of_notMem fresh] at contradict
    omega
  change C.card ≤ (inside a b T C).card + 1
  rw [← full, count]
  exact Nat.add_le_add_right (card_le_card built) 1

noncomputable def boundary (a b : L → V) (T : Finset L) (W : Finset V) : Finset L := by
  classical
  exact T.filter fun l => (a l ∈ W ∧ b l ∉ W) ∨ (b l ∈ W ∧ a l ∉ W)

theorem mem_boundary (a b : L → V) (T : Finset L) (W : Finset V) (l : L) :
    l ∈ boundary a b T W ↔ l ∈ T ∧ ((a l ∈ W ∧ b l ∉ W) ∨ (b l ∈ W ∧ a l ∉ W)) := by
  classical
  simp [boundary]

noncomputable def degree (a b : L → V) (T : Finset L) (v : V) : ℕ := by
  classical
  exact (T.filter (fun l => a l = v)).card + (T.filter (fun l => b l = v)).card

theorem count_endpoint (a : L → V) (T : Finset L) (W : Finset V) :
    (∑ v ∈ W, (T.filter (fun l => a l = v)).card) = ∑ l ∈ T, if a l ∈ W then 1 else 0 := by
  classical
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  simp only [eq_comm, sum_ite_eq']

theorem degree_sum (a b : L → V) (T : Finset L) (W : Finset V) :
    (∑ v ∈ W, degree a b T v) = 2 * (inside a b T W).card + (boundary a b T W).card := by
  classical
  unfold degree
  rw [sum_add_distrib, count_endpoint a T W, count_endpoint b T W]
  simp only [inside, boundary, card_eq_sum_ones, sum_filter, mul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  by_cases ha : a l ∈ W <;> by_cases hb : b l ∈ W <;> simp [ha,hb]

theorem incidence_bound (a b : L → V) (T : Finset L) (W : Finset V)
    (small : ∀ v ∈ W, degree a b T v ≤ 2) :
    2 * (inside a b T W).card + (boundary a b T W).card ≤ 2 * W.card := by
  rw [← degree_sum a b T W]
  calc
    (∑ v ∈ W, degree a b T v) ≤ ∑ _v ∈ W, (2 : ℕ) := sum_le_sum small
    _ = 2 * W.card := by simp [Nat.mul_comm]

theorem class_boundary_le (a b : L → V) {K T : Finset L} (sub : K ⊆ T)
    (bounded : ∀ v, degree a b T v ≤ 2) (v : V) :
    (boundary a b T (component a b K v)).card ≤ 2 := by
  let S := component a b K v
  have pathBound : S.card ≤ (inside a b K S).card + 1 := component_card_le a b K v
  have inLe : (inside a b K S).card ≤ (inside a b T S).card := by
    apply card_le_card
    intro l hl
    obtain ⟨hk, left, right⟩ := (mem_inside a b K S l).1 hl
    exact (mem_inside a b T S l).2 ⟨sub hk, left, right⟩
  have bound := incidence_bound a b T S (fun w _ => bounded w)
  change (boundary a b T S).card ≤ 2
  omega

theorem greedy_colouring {A : Type} [DecidableEq A] (X : Finset A) (neighbours : A → Finset A)
    (bounded : ∀ a ∈ X, (neighbours a).card ≤ 2) (noLoop : ∀ a, a ∉ neighbours a)
    (symm : ∀ a b, a ∈ neighbours b → b ∈ neighbours a) :
    ∃ f : A → Fin 3, ∀ a ∈ X, ∀ b ∈ X, b ∈ neighbours a → f a ≠ f b := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert x X fresh later =>
    obtain ⟨f, coloured⟩ := later (fun a ha => bounded a (mem_insert_of_mem ha))
    let forbidden := (X ∩ neighbours x).image f
    have few : forbidden.card ≤ 2 := card_image_le.trans
      ((card_le_card inter_subset_right).trans (bounded x (mem_insert_self _ _)))
    have spare : ∃ c : Fin 3, c ∉ forbidden := by
      by_contra! all
      have full : forbidden = univ := eq_univ_of_forall all
      simp [full] at few
    obtain ⟨c, hc⟩ := spare
    let g := fun a : A => if a = x then c else f a
    have avoids (y : A) (hy : y ∈ X) (edge : y ∈ neighbours x) : c ≠ f y := by
      intro h
      exact hc (h.symm ▸ mem_image_of_mem f (mem_inter.2 ⟨hy,edge⟩))
    refine ⟨g, ?_⟩
    intro a ha b hb edge
    by_cases awayA : a = x
    · subst a
      by_cases awayB : b = x
      · subst b
        exact (noLoop x edge).elim
      · exact (by simpa [g, awayB] using avoids b ((mem_insert.1 hb).resolve_left awayB) edge)
    · have oldA := (mem_insert.1 ha).resolve_left awayA
      by_cases awayB : b = x
      · subst b
        simpa [g, awayA] using (avoids a oldA (symm x a edge)).symm
      · have oldB := (mem_insert.1 hb).resolve_left awayB
        simpa [g, awayA, awayB] using coloured a oldA b oldB edge

noncomputable def kept (T : Finset L) (diff : L → Bool) : Finset L := T.filter fun l => diff l = false

def allowedColour (a b : L → V) (T : Finset L) (diff : L → Bool) (f : V → Fin 3) : Prop :=
  ∀ l ∈ T, if diff l then f (a l) ≠ f (b l) else f (a l) = f (b l)

theorem equal_links_same_colour (a b : L → V) (T : Finset L) (diff : L → Bool) (f : V → Fin 3)
    (colour : allowedColour a b T diff f) {p q : V} (path : Reach a b (kept T diff) p q) :
    f p = f q := by
  induction path with
  | rel x y h =>
    obtain ⟨l, hl, rfl, rfl⟩ := h
    have hT := mem_filter.1 hl
    simpa [hT.2] using colour l hT.1
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem degree_two_colouring (a b : L → V) (T : Finset L) (diff : L → Bool)
    (bounded : ∀ v, degree a b T v ≤ 2) :
    (∃ f, allowedColour a b T diff f) ↔
    ∀ l ∈ T, diff l = true → ¬ Reach a b (kept T diff) (a l) (b l) := by
  classical
  constructor
  · rintro ⟨f,hf⟩ l hl hd round
    have neq : f (a l) ≠ f (b l) := by simpa [hd] using hf l hl
    exact neq (equal_links_same_colour a b T diff f hf round)
  · intro forbidden
    let K := kept T diff
    let C := component a b K
    let X : Finset (Finset V) := univ.image C
    let neighbours := fun S : Finset V => X.filter fun P => S ≠ P ∧ ∃ l ∈ T,
      (C (a l) = S ∧ C (b l) = P) ∨ (C (b l) = S ∧ C (a l) = P)
    have from_comp (j : V) (S : Finset V) (hs : C j = S) : j ∈ S :=
      hs ▸ (mem_component a b K j j).2 (.refl _)
    have to_comp {i j : V} (hi : i ∈ C j) : C i = C j :=
      (component_eq a b K ((mem_component a b K j i).1 hi)).symm
    have size (S : Finset V) (hs : S ∈ X) : (neighbours S).card ≤ 2 := by
      obtain ⟨v, _, ev⟩ := mem_image.1 hs
      let opposite := fun l => if a l ∈ S then C (b l) else C (a l)
      have sub : neighbours S ⊆ (boundary a b T S).image opposite := by
        intro P hp
        obtain ⟨_, distinct, l, hT, linked⟩ := mem_filter.1 hp
        rcases linked with ⟨left,right⟩ | ⟨right,left⟩
        · have ae : a l ∈ S := from_comp _ S left
          have be : b l ∉ S := fun hb => distinct (ev.symm.trans ((to_comp (ev.symm ▸ hb)).symm.trans right))
          refine mem_image.2 ⟨l, (mem_boundary a b T S l).2 ⟨hT,Or.inl ⟨ae,be⟩⟩, ?_⟩
          simp [opposite, ae, right]
        · have be : b l ∈ S := from_comp _ S right
          have ae : a l ∉ S := fun ha => distinct (ev.symm.trans ((to_comp (ev.symm ▸ ha)).symm.trans left))
          refine mem_image.2 ⟨l, (mem_boundary a b T S l).2 ⟨hT,Or.inr ⟨be,ae⟩⟩, ?_⟩
          simp [opposite, ae, left]
      have bound : (boundary a b T S).card ≤ 2 := by
        rw [← ev]
        exact class_boundary_le a b (fun _ hk => (mem_filter.1 hk).1) bounded v
      exact (card_le_card sub).trans (card_image_le.trans bound)
    have noLoop (S : Finset V) : S ∉ neighbours S := fun h => (mem_filter.1 h).2.1 rfl
    have symmetric (S P : Finset V) (h : S ∈ neighbours P) : P ∈ neighbours S := by
      obtain ⟨_, apart, l, hl, same⟩ := mem_filter.1 h
      have live : P ∈ X := by
        rcases same with ⟨ha,_⟩ | ⟨hb,_⟩
        · exact mem_image.2 ⟨a l,mem_univ _,ha⟩
        · exact mem_image.2 ⟨b l,mem_univ _,hb⟩
      refine mem_filter.2 ⟨live, apart.symm, l, hl, ?_⟩
      rcases same with ⟨ha,hb⟩ | ⟨hb,ha⟩
      · exact Or.inr ⟨hb,ha⟩
      · exact Or.inl ⟨ha,hb⟩
    obtain ⟨put, proper⟩ := greedy_colouring X neighbours size noLoop symmetric
    refine ⟨put ∘ C, ?_⟩
    intro l hl
    have left : C (a l) ∈ X := mem_image_of_mem C (mem_univ _)
    have right : C (b l) ∈ X := mem_image_of_mem C (mem_univ _)
    cases h : diff l with
    | false =>
      have keptL : l ∈ K := mem_filter.2 ⟨hl,h⟩
      have same := component_eq a b K (reach_link a b K l keptL)
      exact congrArg put same
    | true =>
      have distinct : C (a l) ≠ C (b l) := by
        intro same
        exact forbidden l hl h ((mem_component a b K _ _).1 (from_comp _ _ same.symm))
      have adjacency : C (b l) ∈ neighbours (C (a l)) :=
        mem_filter.2 ⟨right, distinct, l, hl, Or.inl ⟨rfl,rfl⟩⟩
      exact proper _ left _ right adjacency

theorem reach_respects {A : Type} (a b : L → V) (T : Finset L) (f : V → A)
    (link : ∀ l ∈ T, f (a l) = f (b l)) {p q : V} (path : Reach a b T p q) : f p = f q := by
  induction path with
  | rel _ _ h =>
    obtain ⟨l, hl, rfl, rfl⟩ := h
    exact link l hl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem empty_boundary_iff (a b : L → V) (T : Finset L) (S : Finset V)
    (empty : boundary a b T S = ∅) (l : L) (hl : l ∈ T) : a l ∈ S ↔ b l ∈ S := by
  classical
  by_cases left : a l ∈ S <;> by_cases right : b l ∈ S
  · simp [left,right]
  · have h := (mem_boundary a b T S l).2 ⟨hl,Or.inl ⟨left,right⟩⟩
    simp [empty] at h
  · have h := (mem_boundary a b T S l).2 ⟨hl,Or.inr ⟨right,left⟩⟩
    simp [empty] at h
  · simp [left,right]

theorem boundary_even_small (a b : L → V) (T : Finset L) (S : Finset V)
    (regular : ∀ p ∈ S, degree a b T p = 2) (few : (boundary a b T S).card ≤ 1) :
    boundary a b T S = ∅ := by
  have sumEq := sum_const_nat regular
  rw [degree_sum a b T S] at sumEq
  apply card_eq_zero.1
  omega

/-- A retained component containing both ends of an inequality uses all of its incidences. -/
theorem loop_closes_class (a b : L → V) (T : Finset L) (diff : L → Bool)
    (bounded : ∀ v, degree a b T v ≤ 2) (l : L) (hl : l ∈ T) (lDiff : diff l = true)
    (loop : Reach a b (kept T diff) (a l) (b l)) :
    let K := kept T diff
    let S := component a b K (a l)
    boundary a b T S = ∅ ∧ (∀ v ∈ S, degree a b T v = 2) ∧
      inside a b T S = insert l (inside a b K S) := by
  classical
  let K := kept T diff
  let S := component a b K (a l)
  have root : a l ∈ S := (mem_component a b K (a l) (a l)).2 (.refl _)
  have pair : b l ∈ S := (mem_component a b K (a l) (b l)).2 loop
  have selected : l ∈ inside a b T S := (mem_inside a b T S l).2 ⟨hl, root, pair⟩
  have skipped : l ∉ inside a b K S := by
    intro h
    have same := (mem_filter.1 ((mem_inside a b K S l).1 h).1).2
    simp [lDiff] at same
  have setLe : insert l (inside a b K S) ⊆ inside a b T S := by
    apply insert_subset selected
    intro j hj
    refine (mem_inside a b T S j).2 ?_
    obtain ⟨hK, left, right⟩ := (mem_inside a b K S j).1 hj
    exact ⟨(mem_filter.1 hK).1, left, right⟩
  have growth := card_le_card setLe
  rw [card_insert_of_notMem skipped] at growth
  have pathBound : S.card ≤ (inside a b K S).card + 1 := component_card_le a b K (a l)
  have upper := incidence_bound a b T S (fun p _ => bounded p)
  have zero : (boundary a b T S).card = 0 := by omega
  have full : (inside a b T S).card = S.card := by omega
  have internal : inside a b T S = insert l (inside a b K S) := by
    symm
    apply eq_of_subset_of_card_le setLe
    rw [card_insert_of_notMem skipped]
    omega
  have sumEq : (∑ p ∈ S, degree a b T p) = 2 * S.card := by rw [degree_sum, full, zero, add_zero]
  have regular (p : V) (hp : p ∈ S) : degree a b T p = 2 := by
    by_contra unequal
    have stricter : degree a b T p < 2 := lt_of_le_of_ne (bounded p) unequal
    have smaller : (∑ p ∈ S, degree a b T p) < ∑ _p ∈ S, (2 : ℕ) :=
      sum_lt_sum (fun q _ => bounded q) ⟨p,hp,stricter⟩
    simp only [sumEq, sum_const_nat (fun _ _ => rfl), Nat.mul_comm] at smaller
    exact (lt_irrefl _ smaller)
  exact ⟨card_eq_zero.1 zero, regular, internal⟩

end PEqualNP.Outside.L_lib_3142_aux.Signed

namespace PEqualNP.Outside.L_lib_3142_aux.Host

open Finset PEqualNP.Outside.L_lib_3142_aux.Signed

variable {n m : ℕ}

def incident (u v : Fin m → Fin n) (i : Fin n) : Finset (Fin m) :=
  univ.filter fun e => u e = i ∨ v e = i

theorem mem_incident (u v : Fin m → Fin n) (i : Fin n) (e : Fin m) :
    e ∈ incident u v i ↔ u e = i ∨ v e = i := by simp [incident]

def active (u v : Fin m → Fin n) (x : Fin m → Bool) (i : Fin n) : Finset (Fin m) :=
  (incident u v i).filter fun e => x e = false

theorem mem_active (u v : Fin m → Fin n) (x : Fin m → Bool) (i : Fin n) (e : Fin m) :
    e ∈ active u v x i ↔ (u e = i ∨ v e = i) ∧ x e = false := by
  simp [active, mem_incident]

def doubleSites (u v : Fin m → Fin n) (x : Fin m → Bool) : Finset (Fin n) :=
  univ.filter fun i => (active u v x i).card = 2

abbrev Sites (u v : Fin m → Fin n) (x : Fin m → Bool) := ↥(doubleSites u v x)

theorem mem_doubleSites (u v : Fin m → Fin n) (x : Fin m → Bool) (i : Fin n) :
    i ∈ doubleSites u v x ↔ (active u v x i).card = 2 := by simp [doubleSites]

noncomputable def numbered (u v : Fin m → Fin n) (x : Fin m → Bool) (i : Sites u v x) :
    { p : Fin m × Fin m // p.1 ≠ p.2 ∧ active u v x i.val = {p.1,p.2} } := by
  have ex : ∃ p : Fin m × Fin m, p.1 ≠ p.2 ∧ active u v x i.val = {p.1,p.2} := by
    obtain ⟨a,b,apart,pair⟩ := card_eq_two.1 ((mem_doubleSites u v x _).1 i.property)
    exact ⟨(a,b),apart,pair⟩
  exact ⟨Classical.choose ex,Classical.choose_spec ex⟩

noncomputable def left (u v : Fin m → Fin n) (x : Fin m → Bool) (i : Sites u v x) : Fin m :=
  (numbered u v x i).val.1

noncomputable def right (u v : Fin m → Fin n) (x : Fin m → Bool) (i : Sites u v x) : Fin m :=
  (numbered u v x i).val.2

theorem numbered_spec (u v : Fin m → Fin n) (x : Fin m → Bool) (i : Sites u v x) :
    left u v x i ≠ right u v x i ∧ active u v x i.val = {left u v x i, right u v x i} :=
  (numbered u v x i).property

theorem active_eq_incident (u v : Fin m → Fin n) (x : Fin m → Bool) (i : Sites u v x)
    (deg : ∀ j : Fin n, (incident u v j).card ≤ 2) :
    active u v x i.val = incident u v i.val := by
  apply eq_of_subset_of_card_le (filter_subset _ _)
  change (incident u v i.val).card ≤ (active u v x i.val).card
  rw [(mem_doubleSites u v x i.val).1 i.property]
  exact deg i.val

def port (u : Fin m → Fin n) (s t : Fin m → Fin 3) (i : Fin n) (e : Fin m) : Fin 3 :=
  if i = u e then s e else t e

def splitAt (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (i : Fin n) : Prop :=
  ((incident u v i).image (port u s t i)).card = 2

noncomputable def kind (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (x : Fin m → Bool)
    (i : Sites u v x) : Bool :=
  decide (port u s t i.val (left u v x i) ≠ port u s t i.val (right u v x i))

theorem kind_iff_split (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (x : Fin m → Bool)
    (i : Sites u v x) (deg : ∀ j : Fin n, (incident u v j).card ≤ 2) :
    kind u v s t x i = true ↔ splitAt u v s t i.val := by
  classical
  rw [splitAt, ← active_eq_incident u v x i deg, (numbered_spec u v x i).2]
  by_cases eq : port u s t i.val (left u v x i) = port u s t i.val (right u v x i)
  · simp [kind, eq]
  · simp [kind, eq, card_insert_of_notMem]

def linkedSites (u v : Fin m → Fin n) (x : Fin m → Bool) (e : Fin m) : Finset (Fin n) :=
  ((univ : Finset (Sites u v x)).filter fun i => e ∈ active u v x i.val).image Subtype.val

theorem mem_linkedSites (u v : Fin m → Fin n) (x : Fin m → Bool) (e : Fin m) (i : Fin n) :
    i ∈ linkedSites u v x e ↔ i ∈ doubleSites u v x ∧ e ∈ active u v x i := by
  constructor
  · rintro hi
    obtain ⟨site, marked, rfl⟩ := mem_image.1 hi
    exact ⟨site.property,(mem_filter.1 marked).2⟩
  · rintro ⟨hi,he⟩
    exact mem_image.2 ⟨⟨i,hi⟩,mem_filter.2 ⟨mem_univ _,he⟩,rfl⟩

theorem degree_eq_linkedSites (u v : Fin m → Fin n) (x : Fin m → Bool) (e : Fin m) :
    degree (left u v x) (right u v x) univ e = (linkedSites u v x e).card := by
  classical
  let A := (univ : Finset (Sites u v x)).filter fun i => left u v x i = e
  let B := (univ : Finset (Sites u v x)).filter fun i => right u v x i = e
  have union : (univ : Finset (Sites u v x)).filter (fun i => e ∈ active u v x i.val) = A ∪ B := by
    ext i
    simp only [A,B,mem_filter,mem_univ,true_and,mem_union,(numbered_spec u v x i).2,mem_insert,mem_singleton]
    exact or_congr eq_comm eq_comm
  have apart : Disjoint A B := by
    refine disjoint_left.2 ?_
    intro i ha hb
    exact (numbered_spec u v x i).1 ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  unfold linkedSites
  rw [card_image_of_injective _ Subtype.coe_injective, union, card_union_of_disjoint apart]
  rfl

theorem linkedSites_subset (u v : Fin m → Fin n) (x : Fin m → Bool) (e : Fin m) :
    linkedSites u v x e ⊆ {u e, v e} := by
  intro i hi
  have h := (mem_active u v x i e).1 ((mem_linkedSites u v x e i).1 hi).2
  simpa [mem_insert,mem_singleton,eq_comm] using h.1

theorem link_degree_bound (u v : Fin m → Fin n) (x : Fin m → Bool) (order : ∀ e, u e < v e) (e : Fin m) :
    degree (left u v x) (right u v x) univ e ≤ 2 := by
  rw [degree_eq_linkedSites]
  calc
    (linkedSites u v x e).card ≤ ({u e, v e} : Finset (Fin n)).card := card_le_card (linkedSites_subset u v x e)
    _ = 2 := by simp [card_insert_of_notMem,(order e).ne]

theorem saturated_linkedSites (u v : Fin m → Fin n) (x : Fin m → Bool) (order : ∀ e, u e < v e) (e : Fin m)
    (full : degree (left u v x) (right u v x) univ e = 2) : linkedSites u v x e = {u e, v e} := by
  apply eq_of_subset_of_card_le (linkedSites_subset u v x e)
  rw [← degree_eq_linkedSites, full]
  simp [card_insert_of_notMem,(order e).ne]

theorem perm_two_pins (p q a b : Fin 3) (places : p ≠ q) (colours : a ≠ b) :
    ∃ C : Equiv.Perm (Fin 3), C p = a ∧ C q = b := by
  let first : Equiv.Perm (Fin 3) := Equiv.swap p a
  have firstP : first p = a := Equiv.swap_apply_left _ _
  have other : first q ≠ a := by
    intro h
    exact places (first.injective (firstP.trans h.symm))
  refine ⟨first.trans (Equiv.swap (first q) b), ?_, ?_⟩
  · change Equiv.swap (first q) b (first p) = a
    rw [firstP, Equiv.swap_apply_of_ne_of_ne other.symm colours]
  · exact Equiv.swap_apply_left _ _

theorem place_colours (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (x : Fin m → Bool)
    (deg : ∀ i, (incident u v i).card ≤ 2) (d : Fin m → Fin 3)
    (allowed : allowedColour (left u v x) (right u v x) univ (kind u v s t x) d) (i : Fin n) :
    ∃ p : Equiv.Perm (Fin 3), ∀ e ∈ active u v x i, p (port u s t i e) = d e := by
  classical
  let A := active u v x i
  by_cases double : A.card = 2
  · let site : Sites u v x := ⟨i, (mem_doubleSites u v x i).2 double⟩
    let a := left u v x site
    let b := right u v x site
    let p := port u s t i a
    let q := port u s t i b
    have opts : A = {a,b} := (numbered_spec u v x site).2
    have pairs (e : Fin m) (he : e ∈ A) : e = a ∨ e = b := by
      simpa only [opts,mem_insert,mem_singleton] using he
    have constraint := allowed site (mem_univ _)
    change (if decide (p ≠ q) then d a ≠ d b else d a = d b) at constraint
    by_cases distinct : p ≠ q
    · have ab : d a ≠ d b := by simpa [distinct] using constraint
      obtain ⟨C, hitA, hitB⟩ := perm_two_pins p q (d a) (d b) distinct ab
      refine ⟨C, ?_⟩
      intro e he
      rcases pairs e he with ea | eb
      · rw [ea]; exact hitA
      · rw [eb]; exact hitB
    · have same : p = q := not_ne_iff.1 distinct
      have ab : d a = d b := by simpa [same] using constraint
      let C := Equiv.swap p (d a)
      have hitA : C p = d a := Equiv.swap_apply_left _ _
      have hitB : C q = d b := by rw [← same, hitA, ab]
      refine ⟨C, ?_⟩
      intro e he
      rcases pairs e he with ea | eb
      · rw [ea]; exact hitA
      · rw [eb]; exact hitB
  · by_cases ne : A.Nonempty
    · obtain ⟨a, ha⟩ := ne
      have le : A.card ≤ (incident u v i).card := card_le_card (filter_subset _ _)
      have one : A.card ≤ 1 := by have bound := deg i; omega
      have eq : ({a} : Finset (Fin m)) = A := eq_of_subset_of_card_le (singleton_subset_iff.2 ha) (by simpa using one)
      refine ⟨Equiv.swap (port u s t i a) (d a), ?_⟩
      intro e he
      have ea : e = a := mem_singleton.1 (eq.symm ▸ (show e ∈ A from he))
      rw [ea]
      exact Equiv.swap_apply_left _ _
    · have empty : A = ∅ := not_nonempty_iff_eq_empty.1 ne
      refine ⟨Equiv.refl _, ?_⟩
      intro e he
      have h : e ∈ A := he
      simp [empty] at h

def Feasible (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (x : Fin m → Bool) : Prop :=
  ∃ c : Fin n → Equiv.Perm (Fin 3), ∀ e : Fin m, x e = false → ∀ j : Fin 3,
    j ≠ t e → c (u e) (s e) ≠ c (v e) j

theorem shares_right_port (l r : Equiv.Perm (Fin 3)) (s t : Fin 3)
    (avoid : ∀ j, j ≠ t → l s ≠ r j) : l s = r t := by
  let pre := r.symm (l s)
  have hpre : r pre = l s := r.apply_symm_apply _
  have target : pre = t := by
    by_contra other
    exact avoid pre other hpre.symm
  simpa [target] using hpre.symm

theorem feasible_colouring (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (x : Fin m → Bool)
    (order : ∀ e, u e < v e) (deg : ∀ i, (incident u v i).card ≤ 2) :
    Feasible u v s t x ↔ ∃ d, allowedColour (left u v x) (right u v x) univ (kind u v s t x) d := by
  classical
  constructor
  · rintro ⟨c, allowed⟩
    let d := fun e => c (u e) (s e)
    have atPort (i : Fin n) (e : Fin m) (he : e ∈ active u v x i) : c i (port u s t i e) = d e := by
      obtain ⟨endpoint, on⟩ := (mem_active u v x i e).1 he
      rcases endpoint with leftEq | rightEq
      · rw [← leftEq]
        simp [port,d]
      · rw [← rightEq]
        have distinct := (order e).ne.symm
        rw [show port u s t (v e) e = t e from if_neg distinct]
        exact (shares_right_port (c (u e)) (c (v e)) (s e) (t e) (allowed e on)).symm
    refine ⟨d, ?_⟩
    intro site _
    let a := left u v x site
    let b := right u v x site
    have ends := (numbered_spec u v x site).2
    have ca := atPort site.val a (by rw [ends]; simp [a])
    have cb := atPort site.val b (by rw [ends]; simp [b])
    have link : d a = d b ↔ port u s t site.val a = port u s t site.val b := by
      rw [← ca, ← cb]
      exact ⟨fun eq => (c site.val).injective eq, congrArg (c site.val)⟩
    change (if decide (port u s t site.val a ≠ port u s t site.val b) then d a ≠ d b else d a = d b)
    by_cases neq : port u s t site.val a ≠ port u s t site.val b
    · simpa [neq] using fun h : d a = d b => neq (link.1 h)
    · simpa [neq] using link.2 (not_ne_iff.1 neq)
  · rintro ⟨d, allowed⟩
    choose c picked using place_colours u v s t x deg d allowed
    refine ⟨c, ?_⟩
    intro e on j different equality
    have leftIn := (mem_active u v x (u e) e).2 ⟨Or.inl rfl,on⟩
    have rightIn := (mem_active u v x (v e) e).2 ⟨Or.inr rfl,on⟩
    have hitL : c (u e) (s e) = d e := by simpa [port] using picked (u e) e leftIn
    have hitR : c (v e) (t e) = d e := by simpa [port,(order e).ne.symm] using picked (v e) e rightIn
    exact different ((c (v e)).injective (equality.symm.trans (hitL.trans hitR.symm)))

def Tagged (u v : Fin m → Fin n) (tag : Fin n → Fin n) : Prop :=
  ∀ i j, tag i = tag j ↔ Relation.EqvGen (fun p q => ∃ e : Fin m, u e = p ∧ v e = q) i j

theorem tag_path (u v : Fin m → Fin n) (tag : Fin n → Fin n) (groups : Tagged u v tag)
    (i j : Fin n) : tag i = tag j ↔ Reach u v univ i j := by
  have edges : Link u v univ = (fun p q => ∃ e : Fin m, u e = p ∧ v e = q) := by
    funext p q
    simp [Link]
  unfold Reach
  rw [edges]
  exact groups i j

theorem tag_at_incident (u v : Fin m → Fin n) (tag : Fin n → Fin n) (groups : Tagged u v tag)
    (i : Fin n) (e : Fin m) (touch : e ∈ incident u v i) : tag (u e) = tag i := by
  rcases (mem_incident u v i e).1 touch with leftEq | rightEq
  · rw [leftEq]
  · rw [← rightEq]
    exact (tag_path u v tag groups _ _).2 (reach_link u v univ e (mem_univ _))

theorem tag_at_active (u v : Fin m → Fin n) (x : Fin m → Bool) (tag : Fin n → Fin n)
    (groups : Tagged u v tag) (i : Fin n) (e : Fin m) (touch : e ∈ active u v x i) : tag (u e) = tag i :=
  tag_at_incident u v tag groups i e (mem_filter.1 touch).1

theorem left_present (u v : Fin m → Fin n) (x : Fin m → Bool) (l : Sites u v x) :
    left u v x l ∈ active u v x l.val := by
  rw [(numbered_spec u v x l).2]
  simp

theorem right_present (u v : Fin m → Fin n) (x : Fin m → Bool) (l : Sites u v x) :
    right u v x l ∈ active u v x l.val := by
  rw [(numbered_spec u v x l).2]
  simp

theorem line_tag (u v : Fin m → Fin n) (x : Fin m → Bool) (tag : Fin n → Fin n)
    (groups : Tagged u v tag) (K : Finset (Sites u v x)) (root e : Fin m)
    (belongs : e ∈ component (left u v x) (right u v x) K root) : tag (u root) = tag (u e) := by
  apply reach_respects (left u v x) (right u v x) K (tag ∘ u) _
    ((mem_component (left u v x) (right u v x) K root e).1 belongs)
  intro l _
  exact (tag_at_active u v x tag groups _ _ (left_present u v x l)).trans
    (tag_at_active u v x tag groups _ _ (right_present u v x l)).symm

def touched (u v : Fin m → Fin n) (S : Finset (Fin m)) : Finset (Fin n) := S.image u ∪ S.image v

theorem mem_touched (u v : Fin m → Fin n) (S : Finset (Fin m)) (i : Fin n) :
    i ∈ touched u v S ↔ ∃ e ∈ S, u e = i ∨ v e = i := by
  simp only [touched, mem_union, mem_image]
  constructor
  · rintro (⟨e,he,hi⟩ | ⟨e,he,hi⟩)
    · exact ⟨e,he,Or.inl hi⟩
    · exact ⟨e,he,Or.inr hi⟩
  · rintro ⟨e,he,left | right⟩
    · exact Or.inl ⟨e,he,left⟩
    · exact Or.inr ⟨e,he,right⟩

theorem touched_saturated (u v : Fin m → Fin n) (x : Fin m → Bool)
    (order : ∀ e, u e < v e) (deg : ∀ i, (incident u v i).card ≤ 2) (S : Finset (Fin m))
    (closed : boundary (left u v x) (right u v x) univ S = ∅)
    (regular : ∀ e ∈ S, degree (left u v x) (right u v x) univ e = 2) (i : Fin n)
    (hi : i ∈ touched u v S) : (active u v x i).card = 2 ∧ (incident u v i).card = 2 ∧ incident u v i ⊆ S := by
  obtain ⟨e,he,edge⟩ := (mem_touched u v S i).1 hi
  have seen : i ∈ linkedSites u v x e := by
    rw [saturated_linkedSites u v x order e (regular e he)]
    simpa [mem_insert,mem_singleton,eq_comm] using edge
  obtain ⟨enough, ha⟩ := (mem_linkedSites u v x e i).1 seen
  let l : Sites u v x := ⟨i,enough⟩
  have shape : active u v x i = {left u v x l, right u v x l} := (numbered_spec u v x l).2
  have replace : active u v x i = incident u v i := active_eq_incident u v x l deg
  have together := empty_boundary_iff (left u v x) (right u v x) univ S closed l (mem_univ _)
  have eEnds : e = left u v x l ∨ e = right u v x l := by
    simpa only [shape,mem_insert,mem_singleton] using ha
  have parts : left u v x l ∈ S ∧ right u v x l ∈ S := by
    rcases eEnds with hL | hR
    · have h : left u v x l ∈ S := hL ▸ he
      exact ⟨h,together.1 h⟩
    · have h : right u v x l ∈ S := hR ▸ he
      exact ⟨together.2 h,h⟩
  have cardActive := (mem_doubleSites u v x i).1 enough
  refine ⟨cardActive, replace ▸ cardActive, ?_⟩
  rw [← replace,shape]
  intro v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with h | h
  · exact h.symm ▸ parts.1
  · exact h.symm ▸ parts.2

theorem touched_tag_iff (u v : Fin m → Fin n) (x : Fin m → Bool) (tag : Fin n → Fin n)
    (order : ∀ e, u e < v e) (deg : ∀ i, (incident u v i).card ≤ 2) (groups : Tagged u v tag)
    (K : Finset (Sites u v x)) (root : Fin m)
    (closed : boundary (left u v x) (right u v x) univ (component (left u v x) (right u v x) K root) = ∅)
    (regular : ∀ e ∈ component (left u v x) (right u v x) K root, degree (left u v x) (right u v x) univ e = 2)
    (i : Fin n) : i ∈ touched u v (component (left u v x) (right u v x) K root) ↔ tag i = tag (u root) := by
  let S := component (left u v x) (right u v x) K root
  constructor
  · intro hi
    obtain ⟨e,he,shape⟩ := (mem_touched u v S i).1 hi
    exact (tag_at_incident u v tag groups _ _ ((mem_incident u v i e).2 shape)).symm.trans
      (line_tag u v x tag groups K root e he).symm
  · intro hi
    have rootHas : root ∈ S := (mem_component (left u v x) (right u v x) K root root).2 (.refl _)
    have atRoot : u root ∈ touched u v S := (mem_touched u v S _).2 ⟨root,rootHas,Or.inl rfl⟩
    have path := (tag_path u v tag groups (u root) i).1 hi.symm
    apply (path_preserves_membership u v univ (touched u v S) _ path).1 atRoot
    intro e _
    constructor
    · intro seen
      have inside := (touched_saturated u v x order deg S closed regular _ seen).2.2
      exact (mem_touched u v S _).2 ⟨e,inside ((mem_incident u v (u e) e).2 (Or.inl rfl)),Or.inr rfl⟩
    · intro seen
      have inside := (touched_saturated u v x order deg S closed regular _ seen).2.2
      exact (mem_touched u v S _).2 ⟨e,inside ((mem_incident u v (v e) e).2 (Or.inr rfl)),Or.inl rfl⟩

noncomputable def splitGroup (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (tag : Fin n → Fin n)
    (g : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => tag i = g ∧ splitAt u v s t i

noncomputable def badGroups (u v : Fin m → Fin n) (s t : Fin m → Fin 3)
    (tag : Fin n → Fin n) : Finset (Fin n) := by
  classical
  exact (univ.image tag).filter fun g =>
    (∀ i : Fin n, tag i = g → (incident u v i).card = 2) ∧ (splitGroup u v s t tag g).card = 1

theorem bad_group_iff (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (tag : Fin n → Fin n) (g : Fin n) :
    g ∈ badGroups u v s t tag ↔ (∃ i, tag i = g) ∧
      (∀ i, tag i = g → (incident u v i).card = 2) ∧ (splitGroup u v s t tag g).card = 1 := by
  classical
  simp [badGroups,mem_image]

theorem mem_splitGroup (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (tag : Fin n → Fin n)
    (g i : Fin n) : i ∈ splitGroup u v s t tag g ↔ tag i = g ∧ splitAt u v s t i := by
  classical
  simp [splitGroup]

/-- A forced inequality inside one equality class identifies an intact marked host component. -/
theorem loop_forces_bad (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (tag : Fin n → Fin n)
    (order : ∀ e, u e < v e) (deg : ∀ i, (incident u v i).card ≤ 2) (groups : Tagged u v tag)
    (x : Fin m → Bool) (l : Sites u v x) (different : kind u v s t x l = true)
    (loop : Reach (left u v x) (right u v x) (kept univ (kind u v s t x)) (left u v x l) (right u v x l)) :
    ∃ g ∈ badGroups u v s t tag, ∀ e, tag (u e) = g → x e = false := by
  classical
  let a := left u v x
  let b := right u v x
  let d := kind u v s t x
  let K := kept univ d
  let S := component a b K (a l)
  let g := tag (u (a l))
  obtain ⟨shut, regular, oneLink⟩ := loop_closes_class a b univ d (link_degree_bound u v x order)
    l (mem_univ _) different loop
  change inside a b univ S = insert l (inside a b K S) at oneLink
  have tagMatches (i : Fin n) : i ∈ touched u v S ↔ tag i = g :=
    touched_tag_iff u v x tag order deg groups K (a l) shut regular i
  have saturation (i : Fin n) (hi : tag i = g) :=
    touched_saturated u v x order deg S shut regular i ((tagMatches i).2 hi)
  have atL : tag l.val = g := (tag_at_active u v x tag groups _ _ (left_present u v x l)).symm
  have splitL := (kind_iff_split u v s t x l deg).1 different
  have exactly : splitGroup u v s t tag g = {l.val} := by
    ext i
    rw [mem_splitGroup, mem_singleton]
    constructor
    · rintro ⟨hi,splitI⟩
      obtain ⟨act, _, inc⟩ := saturation i hi
      let j : Sites u v x := ⟨i, (mem_doubleSites u v x i).2 act⟩
      have ha : a j ∈ S := inc ((mem_filter.1 (left_present u v x j)).1)
      have hb : b j ∈ S := inc ((mem_filter.1 (right_present u v x j)).1)
      have inI : j ∈ inside a b univ S := (mem_inside a b univ S j).2 ⟨mem_univ _,ha,hb⟩
      rw [oneLink] at inI
      rcases mem_insert.1 inI with same | equalSite
      · exact congrArg Subtype.val same
      · have hd : d j = true := (kind_iff_split u v s t x j deg).2 splitI
        have hk : j ∈ K := ((mem_inside a b K S j).1 equalSite).1
        have he : d j = false := (mem_filter.1 hk).2
        simp [hd] at he
    · rintro rfl
      exact ⟨atL,splitL⟩
  refine ⟨g, (bad_group_iff u v s t tag g).2 ⟨⟨l.val,atL⟩,
    fun i hi => (saturation i hi).2.1, by simp [exactly]⟩, ?_⟩
  intro e he
  have enough := (saturation (u e) he).1
  let j : Sites u v x := ⟨u e, (mem_doubleSites u v x _).2 enough⟩
  have presence : e ∈ active u v x (u e) := by
    rw [show active u v x (u e) = incident u v (u e) from active_eq_incident u v x j deg]
    exact (mem_incident u v (u e) e).2 (Or.inl rfl)
  exact ((mem_active u v x (u e) e).1 presence).2

theorem intact_bad_forces_loop (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (tag : Fin n → Fin n)
    (order : ∀ e, u e < v e) (deg : ∀ i, (incident u v i).card ≤ 2) (groups : Tagged u v tag)
    (x : Fin m → Bool) (g : Fin n) (bad : g ∈ badGroups u v s t tag)
    (intact : ∀ e, tag (u e) = g → x e = false) :
    ∃ l : Sites u v x, kind u v s t x l = true ∧
      Reach (left u v x) (right u v x) (kept univ (kind u v s t x)) (left u v x l) (right u v x l) := by
  classical
  obtain ⟨_, full, oneSplit⟩ := (bad_group_iff u v s t tag g).1 bad
  obtain ⟨i, exactly⟩ := card_eq_one.1 oneSplit
  have info : tag i = g ∧ splitAt u v s t i := (mem_splitGroup u v s t tag g i).1 (by simp [exactly])
  have allActive (j : Fin n) (hj : tag j = g) : active u v x j = incident u v j := by
    apply filter_eq_self.2
    intro e he
    exact intact e ((tag_at_incident u v tag groups _ _ he).trans hj)
  have actCard (j : Fin n) (hj : tag j = g) : (active u v x j).card = 2 := by
    rw [allActive j hj]
    exact full j hj
  let l : Sites u v x := ⟨i, (mem_doubleSites u v x i).2 (actCard i info.1)⟩
  let a := left u v x
  let b := right u v x
  let D := kind u v s t x
  let K := kept univ D
  let S := component a b K (a l)
  have ld : D l = true := (kind_iff_split u v s t x l deg).2 info.2
  have rootTag : tag (u (a l)) = g := (tag_at_active u v x tag groups _ _ (left_present u v x l)).trans info.1
  have tagS (e : Fin m) (he : e ∈ S) : tag (u e) = g :=
    (line_tag u v x tag groups K (a l) e he).symm.trans rootTag
  have reg (e : Fin m) (he : e ∈ S) : degree a b univ e = 2 := by
    have both (j : Fin n) (hj : e ∈ incident u v j) : j ∈ linkedSites u v x e := by
      have tagJ := (tag_at_incident u v tag groups _ _ hj).symm.trans (tagS e he)
      exact (mem_linkedSites u v x e j).2 ⟨(mem_doubleSites u v x j).2 (actCard j tagJ), by rwa [allActive j tagJ]⟩
    have leftIn := both (u e) ((mem_incident u v (u e) e).2 (Or.inl rfl))
    have rightIn := both (v e) ((mem_incident u v (v e) e).2 (Or.inr rfl))
    have sub : ({u e, v e} : Finset (Fin n)) ⊆ linkedSites u v x e := insert_subset leftIn (singleton_subset_iff.2 rightIn)
    have low := card_le_card sub
    rw [← degree_eq_linkedSites] at low
    have lower : 2 ≤ degree a b univ e := by simpa [card_insert_of_notMem,(order e).ne] using low
    exact Nat.le_antisymm (link_degree_bound u v x order e) lower
  have small : boundary a b univ S ⊆ {l} := by
    intro j hj
    obtain ⟨_,cross⟩ := (mem_boundary a b univ S j).1 hj
    have ne : j ∉ K := by
      intro hj
      have stays := component_stable a b K (a l) (reach_link a b K j hj)
      rcases cross with ⟨yes,no⟩ | ⟨yes,no⟩
      · exact no (stays.1 yes)
      · exact no (stays.2 yes)
    have marked : D j = true := by
      cases h : D j with
      | true => rfl
      | false => exact (ne (mem_filter.2 ⟨mem_univ _,h⟩)).elim
    have tags : tag j.val = g := by
      rcases cross with ⟨yes,_⟩ | ⟨yes,_⟩
      · exact (tag_at_active u v x tag groups _ _ (left_present u v x j)).symm.trans (tagS _ yes)
      · exact (tag_at_active u v x tag groups _ _ (right_present u v x j)).symm.trans (tagS _ yes)
    have split : j.val ∈ splitGroup u v s t tag g := (mem_splitGroup u v s t tag g j.val).2
      ⟨tags,(kind_iff_split u v s t x j deg).1 marked⟩
    rw [exactly] at split
    exact mem_singleton.2 (Subtype.ext (mem_singleton.1 split))
  have bound : (boundary a b univ S).card ≤ 1 := by simpa using card_le_card small
  have empty := boundary_even_small a b univ S reg bound
  have root : a l ∈ S := (mem_component a b K (a l) (a l)).2 (.refl _)
  have turn : b l ∈ S := (empty_boundary_iff a b univ S empty l (mem_univ _)).1 root
  exact ⟨l, ld, (mem_component a b K (a l) (b l)).1 turn⟩

def Released (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (tag : Fin n → Fin n) (x : Fin m → Bool) : Prop :=
  ∀ g ∈ badGroups u v s t tag, ∃ e : Fin m, tag (u e) = g ∧ x e = true

theorem feasible_iff_released (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (tag : Fin n → Fin n)
    (order : ∀ e, u e < v e) (deg : ∀ i, (incident u v i).card ≤ 2) (groups : Tagged u v tag)
    (x : Fin m → Bool) : Feasible u v s t x ↔ Released u v s t tag x := by
  classical
  rw [feasible_colouring u v s t x order deg,
    degree_two_colouring (left u v x) (right u v x) univ (kind u v s t x) (link_degree_bound u v x order)]
  constructor
  · intro noLoop g hg
    by_contra missing
    have intact (e : Fin m) (tagged : tag (u e) = g) : x e = false :=
      Bool.eq_false_of_not_eq_true (fun yes => missing ⟨e,tagged,yes⟩)
    obtain ⟨l,hd,loop⟩ := intact_bad_forces_loop u v s t tag order deg groups x g hg intact
    exact noLoop l (mem_univ _) hd loop
  · intro released l _ hd loop
    obtain ⟨g,hg,intact⟩ := loop_forces_bad u v s t tag order deg groups x l hd loop
    obtain ⟨e,ht,yes⟩ := released g hg
    simp [intact e ht] at yes

end PEqualNP.Outside.L_lib_3142_aux.Host

namespace PEqualNP.Outside.L_lib_3142_aux.Circuit

open PEqualNP.MetaComplexity Finset
open PEqualNP.Outside.L_lib_3142_aux.Host

def Positive {n : ℕ} : DMFormula n → Prop
  | .lit _ flag => flag = true
  | .and f g | .or f g => Positive f ∧ Positive g

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

def appendGate (xs : List Bool) (g : Gate) : List Bool :=
  xs ++ [g.op.eval (g.inputs.map (fun wire => xs.getD wire false))]

theorem getD_before_last {α : Type} (xs : List α) (b d : α) {w : ℕ} (hw : w < xs.length) :
    (xs ++ [b]).getD w d = xs.getD w d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

theorem getD_at_last {α : Type} (xs : List α) (b d : α) : (xs ++ [b]).getD xs.length d = b := by
  simp [List.getD_eq_getElem?_getD]

theorem gate_fold_length (gs : List Gate) (xs : List Bool) :
    (gs.foldl appendGate xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih => simp [ih, appendGate]; omega

theorem gate_fold_old (gs : List Gate) (xs : List Bool) {w : ℕ} (hw : w < xs.length) :
    (gs.foldl appendGate xs).getD w false = xs.getD w false := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    have hw' : w < (appendGate xs g).length := by simp [appendGate]; omega
    rw [List.foldl_cons, ih _ hw']
    exact getD_before_last xs _ _ hw

inductive OrderedGates : ℕ → List Gate → Prop
  | nil (base : ℕ) : OrderedGates base []
  | cons {base : ℕ} {g : Gate} {gs : List Gate} :
      (∀ w ∈ g.inputs, w < base) → OrderedGates (base+1) gs → OrderedGates base (g::gs)

theorem ordered_append {base : ℕ} {gs hs : List Gate} (og : OrderedGates base gs)
    (oh : OrderedGates (base + gs.length) hs) : OrderedGates base (gs ++ hs) := by
  induction og with
  | nil => simpa using oh
  | @cons base g gs old tail ih =>
    refine OrderedGates.cons old (ih ?_)
    have h : base + 1 + gs.length = base + (g :: gs).length := by simp; omega
    simpa only [h] using oh

theorem ordered_index {base : ℕ} {gs : List Gate} (og : OrderedGates base gs) :
    ∀ j < gs.length, ∀ w ∈ (gs.getD j ⟨.or, []⟩).inputs, w < base+j := by
  induction og with
  | nil => simp
  | @cons base g gs ok tail ih =>
    intro j hj w hw
    cases j with
    | zero => exact ok w (by simpa using hw)
    | succ j =>
      have h : w < base + 1 + j := ih j (by simp at hj; omega) w (by simpa using hw)
      omega

abbrev ExecutionPlan := List Gate × ℕ

def binaryOp (isAnd : Bool) : GateOp := if isAnd then .and else .or

def joinPlan (base : ℕ) (isAnd : Bool) (a b : ExecutionPlan) : ExecutionPlan :=
  ⟨a.1 ++ b.1 ++ [⟨binaryOp isAnd, [a.2,b.2]⟩],
    base + a.1.length + b.1.length⟩

def makePlan {n : ℕ} (name : Fin n → ℕ) (base : ℕ) : DMFormula n → ExecutionPlan
  | .lit i _ => ⟨[], name i⟩
  | .and f g =>
    let a := makePlan name base f
    joinPlan base true a (makePlan name (base + a.1.length) g)
  | .or f g =>
    let a := makePlan name base f
    joinPlan base false a (makePlan name (base + a.1.length) g)

def PlanShape (base letters : ℕ) (plan : ExecutionPlan) : Prop :=
  OrderedGates base plan.1 ∧ plan.2 < base + plan.1.length ∧
    plan.1.length + 1 = letters ∧
    ∀ g ∈ plan.1, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2

theorem join_shape {base l r : ℕ} {a b : ExecutionPlan} (isAnd : Bool)
    (ha : PlanShape base l a) (hb : PlanShape (base + a.1.length) r b) :
    PlanShape base (l+r) (joinPlan base isAnd a b) := by
  obtain ⟨oa, wa, la, ca⟩ := ha
  obtain ⟨ob, wb, lb, cb⟩ := hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ordered_append (ordered_append oa ob)
    apply OrderedGates.cons
    · intro w hw
      simp only [List.length_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with rfl | rfl <;> omega
    · exact OrderedGates.nil _
  · simp [joinPlan]; omega
  · simp [joinPlan]; omega
  · intro g hg
    simp only [joinPlan, List.mem_append, List.mem_singleton] at hg
    rcases hg with (h | h) | rfl
    · exact ca g h
    · exact cb g h
    · cases isAnd <;> simp [binaryOp]

theorem plan_shape {n : ℕ} (name : Fin n → ℕ) (f : DMFormula n) (base : ℕ)
    (valid : ∀ i, name i < base) : PlanShape base f.leaves (makePlan name base f) := by
  induction f generalizing base with
  | lit i _ => exact ⟨OrderedGates.nil _, by simpa [makePlan] using valid i, rfl, by simp [makePlan]⟩
  | and f g ihf ihg | or f g ihf ihg =>
    apply join_shape _ (ihf base valid)
    exact ihg _ (fun i => by have h := valid i; omega)

theorem join_value {base : ℕ} (xs : List Bool) (len : xs.length = base) (isAnd : Bool)
    (a b : ExecutionPlan) (aWithin : a.2 < base + a.1.length) :
    let xv := a.1.foldl appendGate xs
    let yv := b.1.foldl appendGate xv
    ((joinPlan base isAnd a b).1.foldl appendGate xs).getD (joinPlan base isAnd a b).2 false =
      (binaryOp isAnd).eval [xv.getD a.2 false,yv.getD b.2 false] := by
  dsimp only [joinPlan]
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [appendGate]
  have total : (b.1.foldl appendGate (a.1.foldl appendGate xs)).length =
      base+a.1.length+b.1.length := by rw [gate_fold_length, gate_fold_length, len]
  rw [← total, getD_at_last]
  simp only [List.map_cons, List.map_nil]
  have keep := gate_fold_old b.1 (a.1.foldl appendGate xs) (w := a.2)
    (by rw [gate_fold_length, len]; exact aWithin)
  rw [keep]

theorem plan_value {n : ℕ} (name : Fin n → ℕ) (f : DMFormula n) (rf : Positive f)
    (xs : List Bool) (valid : ∀ i, name i < xs.length) :
    let p := makePlan name xs.length f
    (p.1.foldl appendGate xs).getD p.2 false = f.eval (fun i => xs.getD (name i) false) := by
  have step (f g : DMFormula n) (isAnd : Bool)
      (left : ∀ (xs : List Bool), (∀ i, name i < xs.length) →
        let p := makePlan name xs.length f
        (p.1.foldl appendGate xs).getD p.2 false = f.eval (fun i => xs.getD (name i) false))
      (right : ∀ (xs : List Bool), (∀ i, name i < xs.length) →
        let p := makePlan name xs.length g
        (p.1.foldl appendGate xs).getD p.2 false = g.eval (fun i => xs.getD (name i) false))
      (xs : List Bool) (valid : ∀ i, name i < xs.length) :
      let p := makePlan name xs.length (if isAnd then .and f g else .or f g)
      (p.1.foldl appendGate xs).getD p.2 false =
        (if isAnd then DMFormula.and f g else DMFormula.or f g).eval (fun i => xs.getD (name i) false) := by
    let a := makePlan name xs.length f
    let xv := a.1.foldl appendGate xs
    let b := makePlan name (xs.length + a.1.length) g
    let p := joinPlan xs.length isAnd a b
    have hp : makePlan name xs.length (if isAnd then .and f g else .or f g) = p := by cases isAnd <;> rfl
    have hX : xv.length = xs.length + a.1.length := gate_fold_length a.1 xs
    have reads : ∀ i, name i < xv.length := fun i => by rw [hX]; have h := valid i; omega
    have old : ∀ i, xv.getD (name i) false = xs.getD (name i) false :=
      fun i => gate_fold_old a.1 xs (valid i)
    have leftValue : xv.getD a.2 false = f.eval (fun i => xs.getD (name i) false) := left xs valid
    have rightValue : (b.1.foldl appendGate xv).getD b.2 false =
        g.eval (fun i => xs.getD (name i) false) := by
      have h := right xv reads
      dsimp only at h
      rw [hX] at h
      simpa only [b, old] using h
    dsimp only
    rw [hp, join_value xs rfl isAnd a b (plan_shape name f xs.length valid).2.1, leftValue, rightValue]
    cases isAnd <;> simp [binaryOp, GateOp.eval, DMFormula.eval]
  induction f generalizing xs with
  | lit i flag => simp [makePlan, DMFormula.eval, show flag = true from rf]
  | and f g ihf ihg => exact step f g true (ihf rf.1) (ihg rf.2) xs valid
  | or f g ihf ihg => exact step f g false (ihf rf.1) (ihg rf.2) xs valid


def effectiveInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def earlierInputs (base : ℕ) (g : Gate) : Finset ℕ :=
  (effectiveInputs g).toFinset.filter (· < base)

theorem eval_effective (g : Gate) (term : ℕ → Bool) :
    g.op.eval (g.inputs.map term) = g.op.eval ((effectiveInputs g).map term) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> try rfl
  cases inputs <;> rfl

theorem read_missing (xs : List Bool) {i : ℕ} (hi : ¬ i < xs.length) : xs.getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

theorem gate_depends (xs ys : List Bool) (eqLen : xs.length = ys.length) (g : Gate)
    (eqWires : ∀ i ∈ earlierInputs xs.length g, xs.getD i false = ys.getD i false) :
    g.op.eval (g.inputs.map (fun i => xs.getD i false)) =
      g.op.eval (g.inputs.map (fun i => ys.getD i false)) := by
  rw [eval_effective, eval_effective]
  apply congrArg g.op.eval
  apply List.map_congr_left
  intro i hi
  by_cases old : i < xs.length
  · exact eqWires i (by simp [earlierInputs, hi, old])
  · rw [read_missing xs old, read_missing ys (by rwa [← eqLen])]

def backwards (g : Gate) (j : ℕ) (S : Finset ℕ) : Finset ℕ :=
  if j ∈ S then S.erase j ∪ earlierInputs j g else S

def needed (base : ℕ) (gs : List Gate) (S : Finset ℕ) : Finset ℕ :=
  (gs.zipIdx base).foldr (fun (g, j) r => backwards g j r) S

theorem needed_snoc (base : ℕ) (gs : List Gate) (g : Gate) (S : Finset ℕ) :
    needed base (gs++[g]) S = needed base gs (backwards g (base+gs.length) S) := by
  simp [needed, List.zipIdx_append, List.foldr_append]

theorem backwards_bound (g : Gate) (j : ℕ) (S : Finset ℕ) (hb : ∀ i ∈ S, i < j+1) :
    ∀ i ∈ backwards g j S, i < j := by
  intro i hi
  by_cases jS : j ∈ S
  · rw [backwards, ite_eq_left jS] at hi
    rcases mem_union.1 hi with hS | hG
    · have bound := hb i (mem_of_mem_erase hS)
      have ne := ne_of_mem_erase hS
      omega
    · exact (mem_filter.1 hG).2
  · have hS : i ∈ S := by simpa [backwards, jS] using hi
    have bound := hb i hS
    have ne : i ≠ j := fun eq => jS (eq ▸ hS)
    omega

theorem needed_bound (base : ℕ) (gs : List Gate) (S : Finset ℕ)
    (hb : ∀ i ∈ S, i < base+gs.length) : ∀ i ∈ needed base gs S, i < base := by
  induction gs using List.reverseRecOn generalizing S with
  | nil => simpa [needed] using hb
  | append_singleton gs g ih =>
    rw [needed_snoc]
    exact ih _ (backwards_bound g _ S (fun i hi => by simpa [Nat.add_assoc] using hb i hi))

theorem needed_sound (base : ℕ) (gs : List Gate) (S : Finset ℕ)
    (bound : ∀ i ∈ S, i < base+gs.length) (xs ys : List Bool)
    (hx : xs.length = base) (hy : ys.length = base)
    (agree : ∀ i ∈ needed base gs S, xs.getD i false = ys.getD i false) :
    ∀ i ∈ S, (gs.foldl appendGate xs).getD i false = (gs.foldl appendGate ys).getD i false := by
  induction gs using List.reverseRecOn generalizing S with
  | nil => simpa [needed] using agree
  | append_singleton gs g ih =>
    let j := base+gs.length
    let xp := gs.foldl appendGate xs
    let yp := gs.foldl appendGate ys
    have nx : xp.length = j := by simp [xp, j, gate_fold_length, hx]
    have ny : yp.length = j := by simp [yp, j, gate_fold_length, hy]
    have hb : ∀ i ∈ S, i < j+1 := by
      intro i hi
      simpa [j, Nat.add_assoc] using bound i hi
    have prev : ∀ i ∈ backwards g j S, xp.getD i false = yp.getD i false := by
      apply ih _ (backwards_bound g j S hb)
      simpa only [needed_snoc] using agree
    intro i hi
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (appendGate xp g).getD i false = (appendGate yp g).getD i false
    by_cases atGate : i = j
    · subst i
      have reads : ∀ w ∈ earlierInputs xp.length g, xp.getD w false = yp.getD w false := by
        intro w hw
        rw [nx] at hw
        apply prev
        rw [backwards, ite_eq_left hi]
        exact mem_union_right _ hw
      have ev := gate_depends xp yp (nx.trans ny.symm) g reads
      unfold appendGate
      calc
        _ = g.op.eval (g.inputs.map (fun w => xp.getD w false)) := nx ▸ getD_at_last xp _ false
        _ = g.op.eval (g.inputs.map (fun w => yp.getD w false)) := ev
        _ = _ := (ny ▸ getD_at_last yp _ false).symm
    · have old : i < j := by have h := hb i hi; omega
      have inPrev : i ∈ backwards g j S := by
        by_cases h : j ∈ S
        · rw [backwards, ite_eq_left h]
          exact mem_union_left _ (mem_erase.2 ⟨atGate, hi⟩)
        · simpa [backwards, h] using hi
      unfold appendGate
      rw [getD_before_last xp _ _ (by rwa [nx]), getD_before_last yp _ _ (by rwa [ny])]
      exact prev i inPrev

def slots (g : Gate) : ℕ :=
  match g.op with
  | .not => 0
  | _ => 1

theorem slots_le (g : Gate) : slots g ≤ 1 := by cases hop : g.op <;> simp [slots, hop]

theorem earlier_card (base : ℕ) (g : Gate) (hi : g.inputs.length ≤ 2) :
    (earlierInputs base g).card ≤ slots g + 1 := by
  have h1 : (earlierInputs base g).card ≤ (effectiveInputs g).toFinset.card := card_filter_le _ _
  have h2 : (effectiveInputs g).toFinset.card ≤ (effectiveInputs g).length := by
    rw [List.card_toFinset]
    exact (List.dedup_sublist _).length_le
  have h3 : (effectiveInputs g).length ≤ slots g + 1 := by
    cases hop : g.op <;> simp [hop, slots, effectiveInputs, hi]
  exact h1.trans (h2.trans h3)

theorem backwards_card (g : Gate) (j : ℕ) (S : Finset ℕ) (hi : g.inputs.length ≤ 2) :
    (backwards g j S).card ≤ S.card + slots g := by
  by_cases hj : j ∈ S
  · rw [backwards, ite_eq_left hj]
    have h1 := card_union_le (S.erase j) (earlierInputs j g)
    rw [card_erase_of_mem hj] at h1
    have h2 := earlier_card j g hi
    have h3 : 0 < S.card := card_pos.2 ⟨j, hj⟩
    omega
  · simp [backwards, hj]

theorem needed_card (base : ℕ) (gs : List Gate) (S : Finset ℕ)
    (fanin : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    (needed base gs S).card ≤ S.card + (gs.map slots).sum := by
  induction gs using List.reverseRecOn generalizing S with
  | nil => simp [needed]
  | append_singleton gs g ih =>
    rw [needed_snoc]
    have prev := ih (backwards g (base+gs.length) S) (fun h hg => fanin h (List.mem_append_left _ hg))
    have step := backwards_card g (base+gs.length) S (fanin g (by simp))
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

theorem gate_budget (gs : List Gate) : (gs.map slots).sum ≤ gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have h := slots_le g; omega

theorem disjoin_inputs {m : ℕ} (S : Finset (Fin m)) (nonempty : S.Nonempty) :
    ∃ f : DMFormula m, Positive f ∧ f.leaves = S.card ∧
      ∀ x : Fin m → Bool, f.eval x = true ↔ ∃ e ∈ S, x e = true := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at nonempty
  | @insert e S fresh previous =>
    by_cases rest : S.Nonempty
    · obtain ⟨q,positive,leaves,value⟩ := previous rest
      refine ⟨.or (.lit e true) q, ⟨rfl,positive⟩, ?_, ?_⟩
      · simp [DMFormula.leaves,leaves,card_insert_of_notMem fresh,Nat.add_comm]
      · intro x
        change (x e || q.eval x) = true ↔ ∃ i ∈ insert e S, x i = true
        simp only [Bool.or_eq_true, value]
        constructor
        · rintro (one | ⟨i,hi,on⟩)
          · exact ⟨e, mem_insert_self _ _,one⟩
          · exact ⟨i, mem_insert_of_mem hi,on⟩
        · rintro ⟨i,inside,on⟩
          rcases mem_insert.1 inside with ie | other
          · exact Or.inl (ie ▸ on)
          · exact Or.inr ⟨i,other,on⟩
    · have none : S = ∅ := not_nonempty_iff_eq_empty.1 rest
      refine ⟨.lit e true,rfl,?_,?_⟩
      · simp [none,DMFormula.leaves]
      · intro x
        simp [none,DMFormula.eval]

theorem conjoin_groups {A : Type} [DecidableEq A] {m : ℕ} (T : Finset A) (fibres : A → Finset (Fin m))
    (ne : T.Nonempty) (live : ∀ a ∈ T, (fibres a).Nonempty) :
    ∃ f : DMFormula m, Positive f ∧ f.leaves = (∑ a ∈ T, (fibres a).card) ∧
      ∀ x : Fin m → Bool, f.eval x = true ↔ ∀ a ∈ T, ∃ e ∈ fibres a, x e = true := by
  classical
  induction T using Finset.induction_on with
  | empty => simp at ne
  | @insert a T fresh previous =>
    obtain ⟨p,posP,leavesP,valueP⟩ := disjoin_inputs (fibres a) (live a (mem_insert_self _ _))
    by_cases rest : T.Nonempty
    · obtain ⟨q,posQ,leavesQ,valueQ⟩ := previous rest (fun b hb => live b (mem_insert_of_mem hb))
      refine ⟨.and p q,⟨posP,posQ⟩,?_,?_⟩
      · simp [DMFormula.leaves,leavesP,leavesQ,sum_insert,fresh]
      · intro x
        simp only [DMFormula.eval, Bool.and_eq_true, valueP, valueQ]
        constructor
        · intro h b hb
          rcases mem_insert.1 hb with eq | old
          · exact eq.symm ▸ h.1
          · exact h.2 b old
        · intro h
          exact ⟨h a (mem_insert_self _ _), fun b hb => h b (mem_insert_of_mem hb)⟩
    · have none : T = ∅ := not_nonempty_iff_eq_empty.1 rest
      refine ⟨p,posP,?_,?_⟩
      · simp [none,leavesP]
      · intro x
        simp [none,valueP]

def groupEdges {n m : ℕ} (u : Fin m → Fin n) (tag : Fin n → Fin n) (g : Fin n) : Finset (Fin m) :=
  univ.filter fun e => tag (u e) = g

def usedEdges {n m : ℕ} (u : Fin m → Fin n) (tag : Fin n → Fin n) (B : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun e => tag (u e) ∈ B

theorem groupEdges_ne {n m : ℕ} (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (tag : Fin n → Fin n)
    (groups : Tagged u v tag) (g : Fin n) (hg : g ∈ badGroups u v s t tag) : (groupEdges u tag g).Nonempty := by
  obtain ⟨⟨i,hi⟩,size,_⟩ := (bad_group_iff u v s t tag g).1 hg
  obtain ⟨e,he⟩ : (incident u v i).Nonempty := card_pos.1 (by rw [size i hi]; decide)
  exact ⟨e, by simp [groupEdges,(tag_at_incident u v tag groups i e he).trans hi]⟩

theorem sum_groupEdges {n m : ℕ} (u : Fin m → Fin n) (tag : Fin n → Fin n) (B : Finset (Fin n)) :
    (∑ g ∈ B, (groupEdges u tag g).card) = (usedEdges u tag B).card := by
  classical
  have groups : B.biUnion (groupEdges u tag) = usedEdges u tag B := by
    ext e
    simp only [mem_biUnion,usedEdges,groupEdges,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact hg
    · intro hg
      exact ⟨tag (u e), hg, rfl⟩
  have sep : (↑B : Set (Fin n)).PairwiseDisjoint (groupEdges u tag) := by
    intro i _ j _ different
    refine disjoint_left.2 ?_
    intro e ea eb
    have left : tag (u e) = i := (mem_filter.1 ea).2
    have right : tag (u e) = j := (mem_filter.1 eb).2
    exact different (left.symm.trans right)
  rw [← groups, card_biUnion sep]

noncomputable def gatePrice {n m : ℕ} (u : Fin m → Fin n) (tag : Fin n → Fin n) (B : Finset (Fin n)) : ℕ :=
  if B.Nonempty then (usedEdges u tag B).card - 1 else 1

def trueCircuit (m : ℕ) : Circuit := ⟨[⟨.and,[]⟩],m⟩

theorem trueCircuit_eval {m : ℕ} (x : Fin m → Bool) : (trueCircuit m).eval (List.ofFn x) = true := by
  change ((List.ofFn x) ++ [true]).getD m false = true
  simpa using getD_at_last (List.ofFn x) true false

theorem input_read {m : ℕ} (x : Fin m → Bool) (i : Fin m) : (List.ofFn x).getD i.val false = x i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt]

theorem released_circuit {n m : ℕ} (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (tag : Fin n → Fin n)
    (groups : Tagged u v tag) :
    ∃ C : Circuit, Monotone2 C ∧
      (∀ i : Fin C.gates.length, ∀ w ∈ (C.gates.get i).inputs, w < m + i.val) ∧
      C.size = gatePrice u tag (badGroups u v s t tag) ∧
      ∀ x : Fin m → Bool, C.eval (List.ofFn x) = true ↔ Released u v s t tag x := by
  classical
  let B := badGroups u v s t tag
  by_cases used : B.Nonempty
  · obtain ⟨F,positive,letters,evaluate⟩ := conjoin_groups B (groupEdges u tag) used
      (fun g hg => groupEdges_ne u v s t tag groups g hg)
    let plan := makePlan (fun i : Fin m => i.val) m F
    let C : Circuit := ⟨plan.1, plan.2⟩
    have shape : PlanShape m F.leaves plan := plan_shape _ _ m Fin.isLt
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · intro g hg
      obtain ⟨op,size⟩ := shape.2.2.2 g hg
      exact ⟨by simpa using op, by omega⟩
    · intro i w hw
      have get := ordered_index shape.1 i.val i.isLt
      apply get w
      have hlt : i.val < plan.1.length := i.isLt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact hw
    · have size := shape.2.2.1
      rw [letters, sum_groupEdges] at size
      change plan.1.length = gatePrice u tag B
      simp [gatePrice,used]
      omega
    · intro x
      have v := plan_value (fun i : Fin m => i.val) F positive (List.ofFn x)
        (fun i => by simpa using i.isLt)
      have hf : C.eval (List.ofFn x) = F.eval x := by
        change (plan.1.foldl appendGate (List.ofFn x)).getD plan.2 false = F.eval x
        simpa only [plan,List.length_ofFn,input_read] using v
      rw [hf,evaluate]
      simp [Released,B,groupEdges]
  · refine ⟨trueCircuit m, ?_, ?_, ?_, ?_⟩
    · intro g hg
      have eq : g = ⟨.and,[]⟩ := by simpa [trueCircuit] using hg
      simp [eq]
    · intro i w hw
      have belong : (trueCircuit m).gates.get i ∈ (trueCircuit m).gates := List.get_mem _ _
      have eq : (trueCircuit m).gates.get i = ⟨.and,[]⟩ := by simpa only [trueCircuit,List.mem_singleton] using belong
      rw [eq] at hw
      simp at hw
    · change 1 = gatePrice u tag B
      simp [gatePrice,used]
    · intro x
      rw [trueCircuit_eval]
      simp only [true_iff]
      intro g hg
      exact (used ⟨g,hg⟩).elim

theorem used_input_changes {n m : ℕ} (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (tag : Fin n → Fin n)
    (groups : Tagged u v tag) (e : Fin m) (live : e ∈ usedEdges u tag (badGroups u v s t tag)) :
    ∃ x y : Fin m → Bool, (∀ j, j ≠ e → x j = y j) ∧
      ¬ Released u v s t tag x ∧ Released u v s t tag y := by
  classical
  let g := tag (u e)
  let x : Fin m → Bool := fun j => decide (tag (u j) ≠ g)
  let y : Fin m → Bool := fun j => decide (j = e ∨ tag (u j) ≠ g)
  have bad : g ∈ badGroups u v s t tag := (mem_filter.1 live).2
  refine ⟨x,y, ?_, ?_, ?_⟩
  · intro j different
    simp [x,y,different]
  · intro pass
    obtain ⟨j,hj,yes⟩ := pass g bad
    simp [x,hj] at yes
  · intro k hk
    by_cases eq : k = g
    · exact ⟨e, eq.symm, by simp [y]⟩
    · obtain ⟨j,hj⟩ := groupEdges_ne u v s t tag groups k hk
      have ht : tag (u j) = k := (mem_filter.1 hj).2
      exact ⟨j,ht,by simp [y,ht,eq]⟩

theorem support_size_le {m : ℕ} (C : Circuit) (S : Finset (Fin m)) (fan : FanInTwo C)
    (someTrue : ∃ x : Fin m → Bool, C.eval (List.ofFn x) = true)
    (changes : ∀ i ∈ S, ∃ x y : Fin m → Bool, (∀ j, j ≠ i → x j = y j) ∧
      C.eval (List.ofFn x) ≠ C.eval (List.ofFn y)) : S.card ≤ C.size + 1 := by
  classical
  have output : C.output < m + C.size := by
    obtain ⟨x,yes⟩ := someTrue
    by_contra outside
    have len : (C.wires (List.ofFn x)).length = m + C.size := by
      change (C.gates.foldl appendGate (List.ofFn x)).length = _
      simp [gate_fold_length,Circuit.size]
    have empty := read_missing (C.wires (List.ofFn x)) (i := C.output) (by rwa [len])
    simp only [Circuit.eval,empty] at yes
    contradiction
  let goal : Finset ℕ := {C.output}
  let N := needed m C.gates goal
  have one : ∀ i ∈ goal, i < m + C.gates.length := by
    intro i hi
    have eq : i = C.output := mem_singleton.1 hi
    exact eq.symm ▸ output
  have sub : S.image Fin.val ⊆ N := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.1 hw
    by_contra missing
    obtain ⟨x,y,agree,different⟩ := changes i hi
    have reads : ∀ j ∈ N, (List.ofFn x).getD j false = (List.ofFn y).getD j false := by
      intro j hj
      by_cases inRange : j < m
      · let k : Fin m := ⟨j,inRange⟩
        have other : k ≠ i := fun eq => missing ((congrArg Fin.val eq) ▸ hj)
        exact (input_read x k).trans ((agree k other).trans (input_read y k).symm)
      · have a := read_missing (List.ofFn x) (i := j) (by simpa using inRange)
        have b := read_missing (List.ofFn y) (i := j) (by simpa using inRange)
        exact a.trans b.symm
    have same := needed_sound m C.gates goal one (List.ofFn x) (List.ofFn y) (by simp) (by simp)
      reads C.output (mem_singleton_self _)
    exact different same
  have first := card_le_card sub
  rw [card_image_of_injective _ Fin.val_injective] at first
  have middle : N.card ≤ 1 + (C.gates.map slots).sum := by
    simpa only [N,goal,card_singleton] using needed_card m C.gates goal (fun g hg => (fan g hg).2)
  have last := gate_budget C.gates
  change S.card ≤ C.gates.length + 1
  omega

theorem release_gate_minimum {n m : ℕ} (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (tag : Fin n → Fin n)
    (groups : Tagged u v tag) (C : Circuit) (fan : FanInTwo C)
    (computes : ∀ x : Fin m → Bool, C.eval (List.ofFn x) = true ↔ Released u v s t tag x) :
    gatePrice u tag (badGroups u v s t tag) ≤ C.size := by
  classical
  let B := badGroups u v s t tag
  by_cases used : B.Nonempty
  · have yes : C.eval (List.ofFn (fun _ : Fin m => true)) = true := by
      apply (computes _).2
      intro g hg
      obtain ⟨e,he⟩ := groupEdges_ne u v s t tag groups g hg
      exact ⟨e,(mem_filter.1 he).2,rfl⟩
    have size : (usedEdges u tag B).card ≤ C.size + 1 := by
      apply support_size_le C (usedEdges u tag B) fan ⟨_,yes⟩
      intro e he
      obtain ⟨x,y,agree,no,pass⟩ := used_input_changes u v s t tag groups e he
      refine ⟨x,y,agree,?_⟩
      intro same
      exact no ((computes x).1 (same.symm ▸ (computes y).2 pass))
    change gatePrice u tag B ≤ C.size
    simp [gatePrice,used]
    omega
  · have yes : C.eval (List.ofFn (fun _ : Fin m => false)) = true := by
      apply (computes _).2
      intro g hg
      exact (used ⟨g,hg⟩).elim
    have positive : 0 < C.size := by
      by_contra! zero
      have z : C.size = 0 := by omega
      have noGates : C.gates = [] := List.length_eq_zero_iff.1 z
      change (C.gates.foldl appendGate (List.ofFn (fun _ : Fin m => false))).getD C.output false = true at yes
      rw [noGates,List.foldl_nil] at yes
      by_cases h : C.output < m
      · have difference := input_read (fun _ : Fin m => false) ⟨C.output,h⟩
        exact Bool.false_ne_true (difference.symm.trans yes)
      · have difference := read_missing (List.ofFn (fun _ : Fin m => false)) (i := C.output) (by simpa using h)
        exact Bool.false_ne_true (difference.symm.trans yes)
    change gatePrice u tag B ≤ C.size
    simp [gatePrice,used]
    omega

end PEqualNP.Outside.L_lib_3142_aux.Circuit

open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_lib_3142_aux.Host PEqualNP.Outside.L_lib_3142_aux.Circuit

theorem PEqualNP.Outside.L_lib_3142 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m : Nat,
  let V := Fin n
  let E := Fin m
  let Q := Fin 3
  let U := (Finset.univ : Finset V)
  let I := (Finset.univ : Finset E)
  ∀ (u v : E → V) (s t : E → Q) (tag : V → V),
    (∀ e, u e < v e) → Function.Injective (fun e : E => (u e, v e)) →
    let inc := fun (i : V) => I.filter (fun e => u e = i ∨ v e = i)
    (∀ i, (inc i).card ≤ 2) →
    (∀ i j : V, tag i = tag j ↔
      Relation.EqvGen (fun p q => ∃ e : E, u e = p ∧ v e = q) i j) →
    let port := fun (i : V) (e : E) => if i = u e then s e else t e
    let split := fun (i : V) => ((inc i).image (port i)).card = 2
    let bad := (U.image tag).filter (fun g =>
      (∀ i : V, tag i = g → (inc i).card = 2) ∧
      (U.filter (fun i => tag i = g ∧ split i)).card = 1)
    let used := I.filter (fun e => tag (u e) ∈ bad)
    let price := if bad.Nonempty then used.card - 1 else 1
    let feasible := fun (x : E → Bool) => ∃ c : V → Equiv.Perm Q,
      ∀ e : E, x e = false → ∀ j : Q, j ≠ t e → c (u e) (s e) ≠ c (v e) j
    (∀ x : E → Bool, feasible x ↔ ∀ g ∈ bad,
      ∃ e : E, tag (u e) = g ∧ x e = true) ∧
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
      (∀ i : Fin C.gates.length, ∀ w ∈ (C.gates.get i).inputs, w < m + i.val) ∧
      C.size = price ∧ ∀ x : E → Bool, C.eval (List.ofFn x) = true ↔ feasible x) ∧
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : E → Bool, C.eval (List.ofFn x) = true ↔ feasible x) → price ≤ C.size := by
  classical
  dsimp only
  intro n m u v s t tag order _ hdegree htag
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let sourceInc := fun i : Fin n => (univ : Finset (Fin m)).filter (fun e => u e = i ∨ v e = i)
  let sourcePort := fun (i : Fin n) (e : Fin m) => if i = u e then s e else t e
  let sourceSplit := fun i : Fin n => ((sourceInc i).image (sourcePort i)).card = 2
  let sourceSplitGroup := fun g : Fin n => (univ : Finset (Fin n)).filter (fun i => tag i = g ∧ sourceSplit i)
  let sourceBad := ((univ : Finset (Fin n)).image tag).filter (fun g =>
    (∀ i : Fin n, tag i = g → (sourceInc i).card = 2) ∧ (sourceSplitGroup g).card = 1)
  let sourceUsed := (univ : Finset (Fin m)).filter (fun e => tag (u e) ∈ sourceBad)
  let sourcePrice := if sourceBad.Nonempty then sourceUsed.card - 1 else 1
  have incSame (i : Fin n) : sourceInc i = incident u v i := by
    ext e
    simp [sourceInc,incident]
  have portsSame (i : Fin n) (e : Fin m) : sourcePort i e = port u s t i e := by
    by_cases here : i = u e <;> simp [sourcePort,port,here]
  have splitSame (i : Fin n) : sourceSplit i ↔ splitAt u v s t i := by
    have sameCard {A B : Finset (Fin 3)} (same : ∀ c, c ∈ A ↔ c ∈ B) :
        A.card = 2 ↔ B.card = 2 := by
      rw [Finset.ext same]
    unfold sourceSplit splitAt
    apply sameCard
    intro c
    simp [mem_image,incSame,portsSame]
  have splitGroupSame (g : Fin n) : sourceSplitGroup g = splitGroup u v s t tag g := by
    ext i
    simp only [sourceSplitGroup,mem_filter,mem_univ,true_and, mem_splitGroup,splitSame]
  have badSame : sourceBad = badGroups u v s t tag := by
    ext g
    simp only [sourceBad, badGroups,mem_filter,incSame, splitGroupSame,mem_image]
  have usedSame : sourceUsed = usedEdges u tag (badGroups u v s t tag) := by
    ext e
    simp [sourceUsed,usedEdges,badSame]
  have priceSame : sourcePrice = gatePrice u tag (badGroups u v s t tag) := by
    change (if sourceBad.Nonempty then sourceUsed.card - 1 else 1) = _
    by_cases h : sourceBad.Nonempty
    · have h' : (badGroups u v s t tag).Nonempty := by rwa [← badSame]
      rw [ite_eq_left h,gatePrice,ite_eq_left h',usedSame]
    · have h' : ¬ (badGroups u v s t tag).Nonempty := by rwa [← badSame]
      rw [ite_eq_right h,gatePrice,ite_eq_right h']
  have degree (i : Fin n) : (incident u v i).card ≤ 2 := by
    have h : (sourceInc i).card ≤ 2 := hdegree i
    simpa only [incSame] using h
  have groups : Tagged u v tag := htag
  have criterion := feasible_iff_released u v s t tag order degree groups
  change (∀ x : Fin m → Bool, Feasible u v s t x ↔ ∀ g ∈ sourceBad,
    ∃ e : Fin m, tag (u e) = g ∧ x e = true) ∧
    (∃ C : Circuit, Monotone2 C ∧ (∀ i : Fin C.gates.length, ∀ w ∈ (C.gates.get i).inputs, w < m + i.val) ∧
      C.size = sourcePrice ∧ ∀ x : Fin m → Bool, C.eval (List.ofFn x) = true ↔ Feasible u v s t x) ∧
    ∀ C : Circuit, FanInTwo C → (∀ x : Fin m → Bool, C.eval (List.ofFn x) = true ↔ Feasible u v s t x) → sourcePrice ≤ C.size
  rw [badSame,priceSame]
  refine ⟨criterion, ?_, ?_⟩
  · obtain ⟨C, mono, reads, size, values⟩ :=
      released_circuit u v s t tag groups
    exact ⟨C, mono, reads, size, fun x => (values x).trans (criterion x).symm⟩
  · intro C fan values
    exact release_gate_minimum u v s t tag groups C fan (fun x => (values x).trans (criterion x))
