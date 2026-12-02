import PEqualNP.Defs

open scoped BigOperators

namespace PEqualNP.Outside.L_lib_5262

private abbrev Point := Fin 6 → Bool

private def encode (p : Point) : Nat :=
  ∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0

private def ofCode (n : Nat) : Point := fun i => n.testBit i.val

private def table : Finset Point :=
  Finset.univ.filter (fun p => encode p ∈ ({0, 1, 2, 3, 12, 22, 26, 37, 41, 51, 60, 61, 62, 63} : Finset Nat))

private def half (i j : Fin 6) (flag : Bool) : Finset Point :=
  table.filter (fun p => (p i == p j) == flag)

private def bit (v : Bool) : ZMod 4 := if v then 1 else 0

private def counterexample (i j : Fin 6) : Bool × Nat × List (Nat × ZMod 4) :=
  match i.val, j.val with
  | 0, 1 => (false, 21, [(1, 1), (41, 3), (61, 1)])
  | 0, 2 => (false, 20, [(1, 1), (41, 3), (60, 1)])
  | 0, 3 => (false, 24, [(1, 1), (37, 3), (60, 1)])
  | 0, 4 => (false, 20, [(1, 1), (41, 3), (60, 1)])
  | 0, 5 => (true, 20, [(0, 1), (41, 3), (61, 1)])
  | 1, 2 => (false, 36, [(37, 1), (60, 1), (61, 3)])
  | 1, 3 => (false, 40, [(41, 1), (60, 1), (61, 3)])
  | 1, 4 => (true, 36, [(37, 1), (62, 1), (63, 3)])
  | 1, 5 => (false, 36, [(37, 1), (60, 1), (61, 3)])
  | 2, 3 => (true, 49, [(51, 1), (61, 1), (63, 3)])
  | 2, 4 => (true, 20, [(0, 1), (41, 3), (61, 1)])
  | 2, 5 => (true, 24, [(0, 1), (37, 3), (61, 1)])
  | 3, 4 => (true, 24, [(0, 1), (37, 3), (61, 1)])
  | 3, 5 => (true, 20, [(0, 1), (41, 3), (61, 1)])
  | 4, 5 => (true, 49, [(51, 1), (61, 1), (63, 3)])
  | _, _ => (false, 0, [])

private def weight (pairs : List (Nat × ZMod 4)) (p : Point) : ZMod 4 :=
  ((pairs.find? (fun entry => entry.1 == encode p)).map Prod.snd).getD 0

private def Valid (i j : Fin 6) : Prop :=
  let (flag, row, pairs) := counterexample i j
  let S := half i j flag
  ofCode row ∉ S ∧
    (∑ p ∈ S, weight pairs p) = 1 ∧
    ∀ k : Fin 6, (∑ p ∈ S, weight pairs p * bit (p k)) = bit (ofCode row k)

private instance (i j : Fin 6) : Decidable (Valid i j) := by
  unfold Valid
  cases counterexample i j
  rename_i flag data
  cases data
  dsimp
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem allPairs : ∀ i j : Fin 6, i < j → Valid i j := by
  decide +kernel

theorem solve : ¬ (let R : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 12, 22, 26, 37, 41, 51, 60, 61, 62, 63} : Finset Nat)); let bit := fun (v : Bool) => if v then (1 : ZMod 4) else 0; ∃ i j : Fin 6, i < j ∧ ∀ flag : Bool, let S := R.filter (fun p => (p i == p j) == flag); ∀ x : Fin 6 → Bool, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ S, c p) = 1 ∧ ∀ k : Fin 6, (∑ p ∈ S, c p * bit (p k)) = bit (x k)) := by
  intro h
  obtain ⟨i, j, ordered, claim⟩ := h
  have evidence := allPairs i j ordered
  rcases hdata : counterexample i j with ⟨flag, row, pairs⟩
  simp only [Valid, hdata] at evidence
  exact evidence.1 ((claim flag (ofCode row)).mpr ⟨weight pairs, evidence.2⟩)

end PEqualNP.Outside.L_lib_5262

theorem PEqualNP.Outside.L_lib_5262 : ¬ (let R : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 12, 22, 26, 37, 41, 51, 60, 61, 62, 63} : Finset Nat)); let bit := fun (v : Bool) => if v then (1 : ZMod 4) else 0; ∃ i j : Fin 6, i < j ∧ ∀ flag : Bool, let S := R.filter (fun p => (p i == p j) == flag); ∀ x : Fin 6 → Bool, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ S, c p) = 1 ∧ ∀ k : Fin 6, (∑ p ∈ S, c p * bit (p k)) = bit (x k)) :=
  PEqualNP.Outside.L_lib_5262.solve
