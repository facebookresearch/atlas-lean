/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.MerkleStateExtraction
import Mathlib.Data.Nat.Pairing

/-!
# Tests for state extraction

Accepted repeated positions, rejected openings, and unqueried defaults are checked on a
five-leaf tree with `Nat.pair`. Two conflicting accepted openings at length two under a constant
Boolean hash force extraction failure and a collision, both with probability one.
`CSLibExtTest.ComputerScience.MerkleStateExtraction.injective_extraction` specializes
`Cslib.Crypto.MerkleStateExtraction.stateExtraction` to injective
node hashes, giving exact agreement and zero extraction-failure probability.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.MerkleStateExtraction

open Cslib.Crypto Cslib.Crypto.Framework Cslib.Crypto.MerkleStateExtraction

private def pairHash : ℕ × ℕ → ℕ := fun p => Nat.pair p.1 p.2

private def consistent : ℕ × List (Fin 5 × ℕ × List ℕ) :=
  (134327, [(2, 4, [4, 5, 5]), (2, 3, [4, 5, 5]), (2, 3, [4, 5, 5]),
    (0, 1, [2, 19, 5])])

private theorem consistent_transcript :
    agrees pairHash 5 consistent (extractTable pairHash 5 99 consistent) = true ∧
      extractTable pairHash 5 99 consistent 2 = 3 ∧
      extractTable pairHash 5 99 consistent 0 = 1 ∧
      extractTable pairHash 5 99 consistent 1 = 99 ∧
      ¬ IsCollision pairHash (collisionCandidate pairHash 5 99 consistent) := by
  decide

private def conflicting : Bool × List (Fin 2 × Bool × List Bool) :=
  (false, [(0, false, [false]), (0, true, [false])])

private theorem conflicting_transcript :
    MerkleTree.verify (fun _ _ => false) 2 0 false [false] false = true ∧
      MerkleTree.verify (fun _ _ => false) 2 0 true [false] false = true ∧
      extractTable (fun _ => false) 2 true conflicting 0 = false ∧
      extractTable (fun _ => false) 2 true conflicting 1 = true ∧
      agrees (fun _ => false) 2 conflicting
        (extractTable (fun _ => false) 2 true conflicting) = false ∧
      IsCollision (fun _ : Bool × Bool => false)
        (collisionCandidate (fun _ => false) 2 true conflicting) := by
  decide

private noncomputable def constFamily : HashFamily Unit (Bool × Bool) Bool where
  gen := PMF.pure ()
  hash _ _ := false

private theorem failure_probability :
    failureAdvantage constFamily 2 true (PMF.pure ()) (fun _ _ => conflicting) = 1 := by
  unfold failureAdvantage
  change winProb ((PMF.pure ()).bind fun _ => (PMF.pure ()).map fun _ => true) = 1
  rw [PMF.pure_bind, PMF.pure_map, winProb_pure]
  rfl

private theorem collision_probability :
    collAdvantage constFamily
      (reduction constFamily 2 true (PMF.pure ()) (fun _ _ => conflicting)) = 1 := by
  apply collAdvantage_eq_one_of_forall
  intro k ρ
  exact conflicting_transcript.2.2.2.2.2

/-- `CSLibExtTest.ComputerScience.MerkleStateExtraction.injective_extraction` derives agreement,
zero extraction-failure probability, and negligibility for injective node hashes. -/
theorem injective_extraction {K R : ℕ → Type*} [∀ s, Nonempty (R s)]
    (H : (s : ℕ) → HashFamily (K s) (ℕ × ℕ) ℕ)
    (hinj : ∀ s k, Function.Injective ((H s).hash k))
    (size queries : Polynomial ℕ) (default : ℕ → ℕ) (coins : (s : ℕ) → PMF (R s))
    (run : (s : ℕ) → K s → R s → ℕ × List (Fin (size.eval s) × ℕ × List ℕ))
    (hqueries : ∀ s k ρ, (run s k ρ).2.length ≤ queries.eval s) :
    (∀ s k ρ, ∀ o ∈ (run s k ρ).2,
      MerkleTree.verify (Function.curry ((H s).hash k)) (size.eval s)
        o.1 o.2.1 o.2.2 (run s k ρ).1 = true →
      extractTable ((H s).hash k) (size.eval s) (default s) (run s k ρ) o.1 = o.2.1) ∧
      (∀ s, failureAdvantage (H s) (size.eval s) (default s) (coins s) (run s) = 0) ∧
      NegligibleAdv (fun s =>
        failureAdvantage (H s) (size.eval s) (default s) (coins s) (run s)) := by
  have hCR : CollisionResistant H R (fun _ => True) := by
    intro A _
    have hz : (fun s => collAdvantage (H s) (A s)) = fun _ => 0 := by
      funext s
      exact collAdvantage_eq_zero_of_injective (H s) (hinj s) (A s)
    rw [hz]
    exact negligibleAdv_zero
  obtain ⟨ha, hb, _⟩ := stateExtraction H size default coins run
    (fun _ => True) hCR trivial
  -- Use one run per opening. The query bound is precisely the required run bound.
  have hn := (multiOpeningExtraction H (fun s => size.eval s) queries default coins
    (fun s k ρ => ((run s k ρ).1, ⟨(run s k ρ).2.map fun o => [o],
      by simpa only [List.length_map] using hqueries s k ρ⟩)) (fun _ => True) hCR trivial).2.2
  refine ⟨?_, ?_, ?_⟩
  · intro s k ρ
    rcases ha s k ρ with ⟨T, rfl, hT⟩ | hc
    · exact hT
    · exact (hc.1 (hinj s k hc.2)).elim
  · intro s
    have h := hb s
    rw [collAdvantage_eq_zero_of_injective (H s) (hinj s)] at h
    exact le_antisymm h (winProb_nonneg _)
  · simpa only [← List.flatMap_def, List.flatMap_singleton'] using hn

-- The length 2 - s decreases. Only at s = 0 does the hash ignore its inputs, so failure
-- can occur there even under asymptotic security. Split the conflicting claims across runs.
example (t : Fin 2 → ℕ) :
    ∃ o : Fin 2 × ℕ × List ℕ, MerkleTree.verify (fun _ _ => 0) 2 o.1 o.2.1 o.2.2 0 = true ∧
      t o.1 ≠ o.2.1 ∧ ∃ c, MerkleTree.findCollision (fun _ _ => 0) (List.ofFn t)
        o.1 o.2.1 o.2.2 = some c ∧ MerkleTree.IsCollision (fun _ _ => 0) c := by
  let H : ℕ → HashFamily Unit (ℕ × ℕ) ℕ := fun s =>
    ⟨PMF.pure (), fun _ p => if s = 0 then 0 else pairHash p⟩
  have hCR : CollisionResistant H (fun _ => Unit) (fun _ => True) := by
    intro A _
    refine ⟨fun s => if s = 0 then 1 else 0, ?_, ?_⟩
    · intro c
      refine ⟨1, fun s hs => ?_⟩
      simp only [show s ≠ 0 by omega, ↓reduceIte]
      positivity
    · intro s
      by_cases hs : s = 0
      · simpa [hs, collAdvantage] using winProb_le_one (collGame (H s) (A s))
      · have hinj : ∀ k, Function.Injective ((H s).hash k) := by
          rintro k ⟨a, b⟩ ⟨c, d⟩ he
          simpa [H, hs, pairHash, Nat.pair_eq_pair] using he
        simp [collAdvantage_eq_zero_of_injective (H s) hinj, hs]
  let prover : (s : ℕ) → Unit → Unit →
      ℕ × {runs : List (List (Fin (2 - s) × ℕ × List ℕ)) // runs.length ≤ (2 : Polynomial ℕ).eval s}
    | 0, _, _ => (0, ⟨[[(0, 0, [0])], [(0, 1, [0])]], by simp⟩)
    | _ + 1, _, _ => (0, ⟨[], by simp⟩)
  have h := (multiOpeningExtraction H (fun s => 2 - s) 2 (fun _ => 0)
    (fun _ => PMF.pure ()) prover (fun _ => True) hCR trivial).1 0 () ()
  obtain ⟨_, _, o, _, hv, ht, hc⟩ := h t
  exact ⟨o, hv, ht, hc rfl⟩

end CSLibExtTest.ComputerScience.MerkleStateExtraction

end
