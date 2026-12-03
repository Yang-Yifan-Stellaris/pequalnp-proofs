import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137117

open PEqualNP.AndCount

private lemma side_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k))
    (i : Fin k) (v w : Fin k → Bool) (h : ∀ j ∈ F, j < i → v j = w j) :
    AndCountCircuit.sideTrue U B F i v = AndCountCircuit.sideTrue U B F i w := by
  apply Bool.eq_iff_iff.mpr
  change (decide _ = true) ↔ (decide _ = true)
  simp only [decide_eq_true_eq]
  constructor
  · rintro (hv | ⟨j, hj, hji, hjv⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨j, hj, hji, (h j hj hji).symm ▸ hjv⟩
  · rintro (hv | ⟨j, hj, hji, hjw⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨j, hj, hji, h j hj hji ▸ hjw⟩

private lemma fuel_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (m d : ℕ) (i : Fin C.size) (hm : i.val < m) (hd : i.val < d) :
    C.gateValFuel U m i = C.gateValFuel U d i := by
  induction m generalizing d i with
  | zero => omega
  | succ m ih =>
    cases d with
    | zero => omega
    | succ d =>
      simp only [AndCountCircuit.gateValFuel]
      congr 1
      · apply side_congr
        intro j _ hji
        exact ih d j (by omega) (by omega)
      · apply side_congr
        intro j _ hji
        exact ih d j (by omega) (by omega)

private lemma gate_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
      AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) :=
  calc
    C.gateVal U i = C.gateValFuel U (C.size + 1) i :=
      fuel_eq C U C.size (C.size + 1) i i.isLt (by have := i.isLt; omega)
    _ = _ := rfl

private def chosenVars {n : ℕ} (C : AndCountCircuit n) (choice : Fin C.size → Bool)
    (i : Fin C.size) : Finset (Fin n) :=
  if choice i then C.rightVars i else C.leftVars i

private def chosenGates {n : ℕ} (C : AndCountCircuit n) (choice : Fin C.size → Bool)
    (i : Fin C.size) : Finset (Fin C.size) :=
  if choice i then C.rightGates i else C.leftGates i

private def sideFalse {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (choice : Fin C.size → Bool) (i : Fin C.size) : Prop :=
  (∀ a ∈ chosenVars C choice i, a ∉ U) ∧
    ∀ j ∈ chosenGates C choice i, j < i → C.gateVal U j = false

private lemma side_false_iff {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k))
    (i : Fin k) (v : Fin k → Bool) :
    AndCountCircuit.sideTrue U B F i v = false ↔
      (∀ a ∈ B, a ∉ U) ∧ ∀ j ∈ F, j < i → v j = false := by
  simp only [AndCountCircuit.sideTrue, decide_eq_false_iff_not, not_or, not_exists, not_and,
    Bool.not_eq_true]

private lemma eval_false_iff {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    C.eval U = false ↔ (∀ v ∈ C.outVars, v ∉ U) ∧ ∀ i ∈ C.outGates, C.gateVal U i = false := by
  simp only [AndCountCircuit.eval, decide_eq_false_iff_not, not_or, not_exists, not_and,
    Bool.not_eq_true]

private lemma gate_false_of_side {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (choice : Fin C.size → Bool) (i : Fin C.size) (h : sideFalse C U choice i) :
    C.gateVal U i = false := by
  change (∀ a ∈ chosenVars C choice i, a ∉ U) ∧
    (∀ j ∈ chosenGates C choice i, j < i → C.gateVal U j = false) at h
  have hs := (side_false_iff U _ _ i (C.gateVal U)).mpr h
  rw [gate_eq C U i]
  cases hc : choice i <;> simp [chosenVars, chosenGates, hc] at hs <;> simp [hs]

/-- A choice certifies a false input by identifying a false side of each false gate. -/
private def certifies {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (choice : Fin C.size → Bool) : Prop :=
  ∀ i, C.gateVal U i = false → sideFalse C U choice i

private def selectFalse {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (i : Fin C.size) : Bool :=
  AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)

private lemma select_certifies {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    certifies C U (selectFalse C U) := by
  intro i h
  change (∀ a ∈ chosenVars C (selectFalse C U) i, a ∉ U) ∧
    (∀ j ∈ chosenGates C (selectFalse C U) i, j < i → C.gateVal U j = false)
  apply (side_false_iff U _ _ i (C.gateVal U)).mp
  rw [gate_eq C U i] at h
  cases hc : selectFalse C U i
  · rw [chosenVars, chosenGates, hc]
    exact hc
  · change (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)) = true at hc
    have hr : AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U) = false := by
      simpa [hc] using h
    simpa [chosenVars, chosenGates, show selectFalse C U i = true from hc] using hr

private lemma common_false_gate {n : ℕ} (C : AndCountCircuit n) (A B U : Finset (Fin n))
    (choice : Fin C.size → Bool) (ha : certifies C A choice) (hb : certifies C B choice)
    (hsub : U ⊆ A ∪ B) (i : Fin C.size) (hia : C.gateVal A i = false)
    (hib : C.gateVal B i = false) : C.gateVal U i = false := by
  have hsa := ha i hia
  have hsb := hb i hib
  apply gate_false_of_side C U choice i
  constructor
  · intro v hv hmem
    rcases Finset.mem_union.mp (hsub hmem) with hA | hB
    · exact hsa.1 v hv hA
    · exact hsb.1 v hv hB
  · intro j hj hji
    exact common_false_gate C A B U choice ha hb hsub j (hsa.2 j hj hji) (hsb.2 j hj hji)
termination_by i.val
decreasing_by exact hji

private lemma common_false_input {n : ℕ} (C : AndCountCircuit n) (A B U : Finset (Fin n))
    (choice : Fin C.size → Bool) (ha : certifies C A choice) (hb : certifies C B choice)
    (ea : C.eval A = false) (eb : C.eval B = false) (hsub : U ⊆ A ∪ B) : C.eval U = false := by
  have hA := (eval_false_iff C A).mp ea
  have hB := (eval_false_iff C B).mp eb
  apply (eval_false_iff C U).mpr
  constructor
  · intro v hv hvU
    rcases Finset.mem_union.mp (hsub hvU) with hva | hvb
    · exact hA.1 v hv hva
    · exact hB.1 v hv hvb
  · intro i hi
    exact common_false_gate C A B U choice ha hb hsub i (hA.2 i hi) (hB.2 i hi)

private lemma all_false_from_bare {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (choice : Fin C.size → Bool) (hvars : ∀ i, ∀ v ∈ chosenVars C choice i, v ∉ U)
    (i : Fin C.size) : C.gateVal U i = false := by
  apply gate_false_of_side C U choice i
  exact ⟨hvars i, fun j _ _ => all_false_from_bare C U choice hvars j⟩
termination_by i.val

private def atBoundary {n : ℕ} (C : AndCountCircuit n) (I : Finset (Fin n)) : Prop :=
  C.eval I = false ∧ ∀ v : Fin n, v ∉ I → C.eval (insert v I) = true

private lemma samples_separated {n : ℕ} (C : AndCountCircuit n) (A B : Finset (Fin n))
    (ha : atBoundary C A) (hb : atBoundary C B) (choice : Fin C.size → Bool)
    (ca : certifies C A choice) (cb : certifies C B choice) : A = B := by
  have sub {S T : Finset (Fin n)} (hs : atBoundary C S) (ht : atBoundary C T)
      (cs : certifies C S choice) (ct : certifies C T choice) : S ⊆ T := by
    intro v hv
    by_contra notMem
    have hsub : insert v T ⊆ S ∪ T := by
      intro a ha'
      rcases Finset.mem_insert.mp ha' with rfl | h
      · exact Finset.mem_union.mpr (Or.inl hv)
      · exact Finset.mem_union.mpr (Or.inr h)
    have hf := common_false_input C S T (insert v T) choice cs ct hs.1 ht.1 hsub
    simp [ht.2 v notMem] at hf
  exact Finset.Subset.antisymm (sub ha hb ca cb) (sub hb ha cb ca)

private lemma gate_false_of_unique {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (base : Fin C.size → Bool) (cert : certifies C U base)
    (unique : ∀ choice, certifies C U choice → choice = base) (i : Fin C.size) :
    C.gateVal U i = false := by
  by_contra h
  let changed : Fin C.size → Bool := Function.update base i (!base i)
  have hc : certifies C U changed := by
    intro j hj
    by_cases he : j = i
    · subst j
      exact (h hj).elim
    · have heq : changed j = base j := by simp [changed, he]
      simpa only [sideFalse, chosenVars, chosenGates, heq] using cert j hj
  have same := congrFun (unique changed hc) i
  cases hi : base i <;> simp [changed, hi] at same

private lemma vertex_iff_allowed {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (bound : atBoundary C U) (base : Fin C.size → Bool) (cert : certifies C U base)
    (hall : ∀ i, C.gateVal U i = false) (v : Fin n) :
    v ∈ U ↔ v ∉ C.outVars ∧ ∀ i, v ∉ chosenVars C base i := by
  have eo := (eval_false_iff C U).mp bound.1
  constructor
  · exact fun h => ⟨fun out => eo.1 v out h, fun i raw => (cert i (hall i)).1 v raw h⟩
  · rintro ⟨outside, bare⟩
    by_contra hm
    have hraw : ∀ i, ∀ a ∈ chosenVars C base i, a ∉ insert v U := by
      intro i a ha hmem
      rcases Finset.mem_insert.mp hmem with rfl | h
      · exact bare i ha
      · exact (cert i (hall i)).1 a ha h
    have hz : C.eval (insert v U) = false := by
      apply (eval_false_iff C (insert v U)).mpr
      constructor
      · intro a ha hmem
        rcases Finset.mem_insert.mp hmem with rfl | h
        · exact outside ha
        · exact eo.1 a ha h
      · intro i _
        exact all_false_from_bare C (insert v U) base hraw i
    simp [bound.2 v hm] at hz

/-- The admissible side choices form a product of three subsets of Bool. -/
private lemma product_ne_three : ∀ allowed : Fin 3 → Bool → Bool,
    (Finset.univ.filter (fun choice : Fin 3 → Bool => ∀ i, allowed i (choice i) = true)).card ≠ 3 := by
  decide +kernel

private lemma no_three_gates {n : ℕ} (C : AndCountCircuit n) (hsize : C.size ≤ 3)
    (samples : Fin 8 → Finset (Fin n)) (hinj : Function.Injective samples)
    (hboundary : ∀ a, atBoundary C (samples a)) (v : Fin n)
    (hcount : (Finset.univ.filter (fun a => v ∈ samples a)).card = 3) : False := by
  let pick (a : Fin 8) : Fin C.size → Bool := selectFalse C (samples a)
  have hp (a : Fin 8) : certifies C (samples a) (pick a) := select_certifies C (samples a)
  have same {a b : Fin 8} {choice : Fin C.size → Bool}
      (ha : certifies C (samples a) choice) (hb : certifies C (samples b) choice) : a = b :=
    hinj (samples_separated C (samples a) (samples b) (hboundary a) (hboundary b) choice ha hb)
  have ip : Function.Injective pick := by
    intro a b hab
    exact same (hp a) (hab ▸ hp b)
  have h8 : 8 ≤ 2 ^ C.size := by
    simpa [Fintype.card_pi_const] using Fintype.card_le_of_injective pick ip
  have hk : C.size = 3 := by
    by_contra hh
    have h2 : C.size ≤ 2 := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h2
    omega
  have surj : Function.Surjective pick := by
    apply ((Fintype.bijective_iff_injective_and_card pick).mpr ⟨ip, ?_⟩).2
    simp [hk]
  have uniq (a : Fin 8) (choice : Fin C.size → Bool) (hc : certifies C (samples a) choice) :
      choice = pick a := by
    obtain ⟨b, rfl⟩ := surj choice
    rw [same (hp b) hc]
  have hall (a : Fin 8) (i : Fin C.size) : C.gateVal (samples a) i = false :=
    gate_false_of_unique C (samples a) (pick a) (hp a) (uniq a) i
  have member (a : Fin 8) := vertex_iff_allowed C (samples a) (hboundary a) (pick a) (hp a) (hall a) v
  have hout : v ∉ C.outVars := by
    have exist : (Finset.univ.filter (fun a => v ∈ samples a)).Nonempty := by
      apply Finset.card_pos.mp
      omega
    obtain ⟨a, ha⟩ := exist
    exact ((member a).mp ((Finset.mem_filter.mp ha).2)).1
  let code (a : Fin 8) (i : Fin 3) : Bool := pick a ((finCongr hk).symm i)
  let allow (i : Fin 3) (b : Bool) : Bool :=
    decide (v ∉ if b then C.rightVars ((finCongr hk).symm i) else C.leftVars ((finCongr hk).symm i))
  have bij : Function.Bijective code := by
    apply (Fintype.bijective_iff_injective_and_card code).mpr
    refine ⟨?_, by simp⟩
    intro a b hab
    apply ip
    funext i
    simpa only [code, Equiv.symm_apply_apply] using congrFun hab ((finCongr hk) i)
  have counted := Finset.card_bijective code bij (s := Finset.univ.filter (fun a => v ∈ samples a))
    (t := Finset.univ.filter (fun digits : Fin 3 → Bool => ∀ i, allow i (digits i) = true)) (by
      intro a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, member a, code, allow,
        decide_eq_true_eq, chosenVars]
      constructor
      · exact fun h i => h.2 ((finCongr hk).symm i)
      · intro h
        refine ⟨hout, fun i => ?_⟩
        simpa only [Equiv.symm_apply_apply] using h ((finCongr hk) i))
  exact product_ne_three allow (counted.symm.trans hcount)

private def samples (i : Fin 8) : Finset (Fin 8) :=
  ([{0, 2, 3}, {0, 3, 4}, {1, 3, 4}, {1, 2, 3, 5},
    {0, 4, 6}, {1, 4, 6}, {0, 2, 7}, {2, 5, 7}] : List (Finset (Fin 8))).getD i.val ∅

private lemma samples_injective : Function.Injective samples := by
  change ∀ i j : Fin 8, samples i = samples j → i = j
  decide +kernel

private def neighbor (i u : Fin 8) : Fin 8 :=
  (([[0, 0, 0, 0, 2, 0, 2, 3], [0, 0, 4, 0, 0, 0, 3, 3],
    [1, 0, 4, 0, 0, 4, 3, 1], [1, 0, 0, 0, 2, 0, 2, 1],
    [0, 0, 4, 6, 0, 0, 0, 4], [1, 0, 4, 6, 0, 4, 0, 1],
    [0, 0, 0, 7, 2, 0, 2, 0], [5, 7, 0, 7, 2, 0, 2, 0]] : List (List (Fin 8))).getD i.val []).getD u.val 0

end PEqualNP.Outside.L_meta_137117

open PEqualNP.Outside.L_meta_137117

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 600000 in
theorem PEqualNP.Outside.L_meta_137117 :
(¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  intro witness
  obtain ⟨C, _, size, computes⟩ := witness
  apply no_three_gates C size samples samples_injective _ 1 (by decide +kernel)
  intro index
  apply computes (samples index)
  constructor
  · revert index
    dsimp only
    decide +kernel
  · intro u missing
    refine ⟨neighbor index u, ?_, ?_⟩ <;> revert index u missing <;> (try dsimp only) <;> decide +kernel
