import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_82887

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def Agree (S : Finset ℕ) (a b : List Bool) : Prop :=
  ∀ i ∈ S, a.getD i false = b.getD i false

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem readNew (w : List Bool) (v : Bool) : (w ++ [v]).getD w.length false = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
  simp

private theorem readOther (w : List Bool) (v : Bool) (i : ℕ) (hi : i ≠ w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt h)]
    have h₁ : w[i]? = none := List.getElem?_eq_none (by omega)
    have h₂ : ([v] : List Bool)[i - w.length]? = none := List.getElem?_eq_none (by simp; omega)
    rw [h₁, h₂]

/-- Expanding a relevant gate replaces one observed wire with at most two inputs. -/
private theorem smallSupport (gates : List Gate) : ∀ n out : ℕ,
    (∀ g ∈ gates, g.inputs.length ≤ 2) →
    ∃ S : Finset ℕ, S.card ≤ gates.length + 1 ∧
      ∀ a b : List Bool, a.length = n → b.length = n → Agree S a b →
        (gates.foldl step a).getD out false = (gates.foldl step b).getD out false := by
  induction gates with
  | nil =>
    intro n out _
    refine ⟨{out}, by simp, ?_⟩
    intro a b _ _ hab
    exact hab out (Finset.mem_singleton_self out)
  | cons g gs ih =>
    intro n out hfan
    obtain ⟨S, hcard, htrace⟩ := ih (n + 1) out (fun t ht => hfan t (List.mem_cons_of_mem _ ht))
    let T := if n ∈ S then S.erase n ∪ g.inputs.toFinset else S
    refine ⟨T, ?_, ?_⟩
    · change T.card ≤ gs.length + 1 + 1
      by_cases hn : n ∈ S
      · have he := Finset.card_erase_of_mem hn
        have hp := Finset.card_pos.mpr ⟨n, hn⟩
        have hg := g.inputs.toFinset_card_le.trans (hfan g (List.mem_cons_self ..))
        have hu := Finset.card_union_le (S.erase n) g.inputs.toFinset
        simp only [T, ite_eq_left hn]
        omega
      · simp only [T, ite_eq_right hn]
        omega
    · intro a b ha hb hab
      simp only [List.foldl_cons]
      apply htrace (step a g) (step b g) (by simp [step, ha]) (by simp [step, hb])
      intro i hi
      by_cases hin : i = n
      · subst i
        have hm : (g.inputs.map fun k => a.getD k false) = g.inputs.map (fun k => b.getD k false) := by
          apply List.map_congr_left
          intro k hk
          exact hab k (by simp [T, hi, List.mem_toFinset.mpr hk])
        calc
          (step a g).getD n false = g.op.eval (g.inputs.map fun k => a.getD k false) :=
            by simpa only [step, ha] using readNew a (g.op.eval (g.inputs.map fun k => a.getD k false))
          _ = g.op.eval (g.inputs.map fun k => b.getD k false) := congrArg g.op.eval hm
          _ = (step b g).getD n false :=
            by simpa only [step, hb] using (readNew b (g.op.eval (g.inputs.map fun k => b.getD k false))).symm
      · have hm : i ∈ T := by
          by_cases hn : n ∈ S
          · simpa only [T, ite_eq_left hn] using
              Finset.mem_union_left g.inputs.toFinset (Finset.mem_erase.mpr ⟨hin, hi⟩)
          · simpa only [T, ite_eq_right hn] using hi
        calc
          (step a g).getD i false = a.getD i false := readOther a _ i (fun he => hin (he.trans ha))
          _ = b.getD i false := hab i hm
          _ = (step b g).getD i false := (readOther b _ i (fun he => hin (he.trans hb))).symm

private def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (2827520136 * 2 ^ 32 + 2290649224) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

private def original (i : Fin 6) (k : Fin 6) : Bool :=
  (([2, 1, 57, 53, 45, 29] : List ℕ).getD i.val 0).testBit k.val

private def changed (i : Fin 6) (k : Fin 6) : Bool :=
  if k = i then !(original i k) else original i k

private theorem separates : ∀ i, target (original i) ≠ target (changed i) := by
  decide +kernel

private theorem necessary (C : Circuit) (hfan : FanInTwo C)
    (hfun : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) : 5 ≤ C.size := by
  obtain ⟨S, hcard, htrace⟩ := smallSupport C.gates 6 C.output (fun g hg => (hfan g hg).2)
  have required (i : Fin 6) : i.val ∈ S := by
    by_contra hn
    have hag : Agree S (List.ofFn (original i)) (List.ofFn (changed i)) := by
      intro k hk
      by_cases hl : k < 6
      · have hne : (⟨k, hl⟩ : Fin 6) ≠ i := by
          intro he
          have hv : k = i.val := congrArg Fin.val he
          exact hn (hv ▸ hk)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hl,
          Option.getD_some, changed, ite_eq_right hne]
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_right hl,
          Option.getD_none]
    have he : C.eval (List.ofFn (original i)) = C.eval (List.ofFn (changed i)) :=
      htrace _ _ (by simp) (by simp) hag
    exact separates i ((hfun (original i)).symm.trans (he.trans (hfun (changed i))))
  have hsub : Finset.range 6 ⊆ S := by
    intro i hi
    exact required ⟨i, Finset.mem_range.mp hi⟩
  have hsix := Finset.card_le_card hsub
  simp only [Finset.card_range] at hsix
  change S.card ≤ C.size + 1 at hcard
  omega

private def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [2, 7]⟩,
    ⟨.or, [1, 8]⟩, ⟨.and, [0, 9]⟩], 10⟩

private theorem witnessMono : Monotone2 witness := by
  simp [Monotone2, witness]

private theorem witnessTable : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem solve (s : ℕ) (h : HasCircuitSize 6 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := by
  obtain ⟨C, hfan, hsize, hfun⟩ := h
  exact ⟨witness, witnessMono, (necessary C hfan hfun).trans hsize, witnessTable⟩

end PEqualNP.Outside.L_meta_82887

theorem PEqualNP.Outside.L_meta_82887 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (2827520136 * 2 ^ 32 + 2290649224) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (2827520136 * 2 ^ 32 + 2290649224) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_82887.solve
