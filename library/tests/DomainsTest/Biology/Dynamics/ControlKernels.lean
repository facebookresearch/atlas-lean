/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ControlKernels
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Tests for control kernels of Boolean networks

The network `net` on two nodes updates `(x₀, x₁)` to `(x₀, x₀ ∨ x₁)`. The tests check that node `0`
is its only input node, that its periodic states are exactly its fixed points `(0, 0)`, `(0, 1)` and
`(1, 1)`, that the input node alone is a control kernel of `(1, 1)`, that every control set of
`(0, 0)` is the whole node set and every control kernel of `(0, 0)` has two nodes, that `{1}` is a
set of distinguishing nodes of `(0, 0)`, and that `(0, 1)` has a control kernel. The network `flip`
updates `(x₀, x₁)` to `(x₀, ¬x₁)`; the tests check that `(1, 0)` lies on a cycle of `flip` of
length two and that pinning the input node to on controls `flip` to that cycle.

The network `orNet` updates `(x₀, x₁)` to `(x₀ ∨ x₁, x₀ ∨ x₁)`. The tests check that it has no
input node, that `{0}` and then `{1}`, followed by empty rounds, form an iterative pinning of
`(0, 0)`, that pinning node `0` to off creates the fixed point `(0, 1)`, which is not periodic for
`orNet`, that the size bounds of this iterative pinning give every control kernel of `(0, 0)` one
or two nodes, and that every control set of `(0, 0)` is the whole node set.
-/

namespace DomainsTest.Biology.Dynamics.ControlKernels

open Function Domains.Biology.Dynamics.ControlKernels

private def net : (Fin 2 → Bool) → Fin 2 → Bool := fun x => ![x 0, x 0 || x 1]

private def flip : (Fin 2 → Bool) → Fin 2 → Bool := fun x => ![x 0, !x 1]

-- Every positive iterate of an idempotent update is the update itself.
private theorem iterate_succ_of_idem {G : (Fin 2 → Bool) → Fin 2 → Bool}
    (hG : ∀ y, G (G y) = G y) (k : ℕ) (y : Fin 2 → Bool) : G^[k + 1] y = G y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih, hG]

-- The periodic states of an idempotent update are its fixed points.
private theorem mem_periodicPts_iff_of_idem {G : (Fin 2 → Bool) → Fin 2 → Bool}
    (hG : ∀ y, G (G y) = G y) (x : Fin 2 → Bool) : x ∈ periodicPts G ↔ G x = x := by
  constructor
  · intro hx
    obtain ⟨p, hp, hpx⟩ := mem_periodicPts.mp hx
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact (iterate_succ_of_idem hG q x).symm.trans hpx.eq
  · intro hx
    exact mk_mem_periodicPts one_pos hx

-- For an idempotent update fixing `a`, the distinguishing sets of `a` are exactly the sets on which
-- every other fixed point differs from `a`.
private theorem isDistinguishingSet_iff_of_idem {G : (Fin 2 → Bool) → Fin 2 → Bool}
    (hG : ∀ y, G (G y) = G y) {a : Fin 2 → Bool} (ha : G a = a) {D : Finset (Fin 2)} :
    IsDistinguishingSet G a D ↔ ∀ b, G b = b → b ≠ a → ∃ i ∈ D, b i ≠ a i := by
  rw [isDistinguishingSet_iff_isWitnessSet ha fun x hx => (mem_periodicPts_iff_of_idem hG x).mp hx]
  exact Iff.rfl

-- Node `0` is the only input node of `net`.
private theorem inputNodes_net : inputNodes net = {0} := by
  ext p
  fin_cases p
  · simp [net]
  · simp only [mem_inputNodes, Finset.mem_singleton]
    constructor
    · intro h
      have h10 := h ![true, false]
      simp [net] at h10
    · intro h
      exact absurd h (by decide)

-- Pinning node `0` to on moves `(0, 0)` to `(1, 0)`.
example : pin net {0} ![true, true] ![false, false] = ![true, false] := by decide

private theorem fixed₀₀ : IsFixedPt net ![false, false] := by decide

private theorem fixed₁₁ : IsFixedPt net ![true, true] := by decide

-- The periodic states of `net` are exactly its fixed points `(0, 0)`, `(0, 1)` and `(1, 1)`.
private theorem periodicPts_net (x : Fin 2 → Bool) :
    x ∈ periodicPts net ↔ x = ![false, false] ∨ x = ![false, true] ∨ x = ![true, true] := by
  rw [mem_periodicPts_iff_of_idem (G := net) (by decide)]
  revert x
  decide

-- The input node alone is a control kernel of `(1, 1)`.
example : IsControlKernel net ![true, true] {0} := by
  refine ⟨⟨fun i _ t => by rw [iterate_fixed fixed₁₁], fun x hx => ⟨1, 0, ?_⟩⟩, fun S hS => ?_⟩
  · have h0 : x 0 = true := hx 0 (by simp)
    funext i
    fin_cases i <;> simp [pin, net, h0]
  · simpa [inputNodes_net] using Finset.card_le_card hS.inputNodes_subset

-- Every control set of `(0, 0)` is the whole node set.
example (S : Finset (Fin 2)) (hS : IsControlSet net ![false, false] S) : S = Finset.univ := by
  have h0 : (0 : Fin 2) ∈ S := hS.inputNodes_subset (by simp [inputNodes_net])
  obtain ⟨i, hi, hne⟩ := hS.isWitnessSet fixed₀₀ ![false, true] (by decide) (by decide)
  have h1 : (1 : Fin 2) ∈ S := by
    fin_cases i
    · exact absurd rfl hne
    · exact hi
  ext j
  fin_cases j <;> simpa

-- The size bounds, with the distinguishing set `{1}` and no later round, give every control kernel
-- of `(0, 0)` exactly two nodes.
example (K : Finset (Fin 2)) (hK : IsControlKernel net ![false, false] K) : K.card = 2 := by
  have hG : ∀ x, pin net (inputNodes net ∪ ({1} ∪ (Finset.Icc 2 1).biUnion fun _ => {1}))
      ![false, false] x = ![false, false] := by
    intro x
    funext i
    fin_cases i <;> simp [pin, inputNodes_net]
  have h := hK.card_bounds (fun _ => {1}) 1 ?_ (fun i _ t => by rw [iterate_fixed fixed₀₀]) ?_
  · simp only [inputNodes_net, Finset.card_singleton] at h
    simp at h
    omega
  · intro D hD
    rw [inputNodes_net] at hD
    have hfix : pin net {0} ![false, false] ![false, true] = ![false, true] := by decide
    have hfix₀ : pin net {0} ![false, false] ![false, false] = ![false, false] := by decide
    obtain ⟨t, i, hi, hne⟩ := hD.2 ![false, true] (mk_mem_periodicPts one_pos hfix)
      fun t => by rw [iterate_fixed hfix₀]; decide
    rw [iterate_fixed hfix] at hne
    have h1 : (1 : Fin 2) ∈ D := by
      fin_cases i
      · exact absurd rfl hne
      · exact hi
    simpa using Finset.card_le_card (Finset.singleton_subset_iff.mpr h1)
  · intro b hb
    obtain ⟨p, hp, hpb⟩ := mem_periodicPts.mp hb
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have hb' := hpb.eq
    rw [iterate_succ_apply', hG] at hb'
    exact ⟨0, hb'⟩

-- `{1}` is a set of distinguishing nodes of the fixed point `(0, 0)` of `net`.
example : IsDistinguishingSet net ![false, false] {1} := by
  have hF : periodicPts net ⊆ fixedPoints net := fun x hx => by
    rcases (periodicPts_net x).mp hx with rfl | rfl | rfl <;> decide
  rw [isDistinguishingSet_iff_isWitnessSet fixed₀₀ hF]
  intro u hu hne
  have key : ∀ v : Fin 2 → Bool, IsFixedPt net v → v ≠ ![false, false] →
      v 1 ≠ ![false, false] 1 := by decide
  exact ⟨1, Finset.mem_singleton_self 1, key u (mem_fixedPoints.mp hu) hne⟩

-- `(1, 0)` lies on a cycle of `flip` of length two, and pinning the input node `0` to on controls
-- `flip` to that cycle.
example : ¬ IsFixedPt flip ![true, false] ∧ IsPeriodicPt flip 2 ![true, false] ∧
    IsControlSet flip ![true, false] {0} := by
  refine ⟨by decide, ?_, fun i hi t => ?_, fun x hx => ?_⟩
  · funext i
    fin_cases i <;> rfl
  · rw [Finset.mem_singleton.mp hi]
    exact iterate_apply_of_mem_inputNodes (by decide) _ t
  · have h0 : x 0 = true := hx 0 (by simp)
    cases h1 : x 1
    · exact ⟨0, 0, by funext i; fin_cases i <;> simp [h0, h1]⟩
    · exact ⟨0, 1, by funext i; fin_cases i <;> simp [flip, h0, h1]⟩

-- The fixed point `(0, 1)` of `net` has a control kernel.
example : ∃ K, IsControlKernel net ![false, true] K :=
  exists_isControlKernel_of_isFixedPt (by decide)

-- The network `orNet` updates `(x₀, x₁)` to `(x₀ ∨ x₁, x₀ ∨ x₁)`.
private def orNet : (Fin 2 → Bool) → Fin 2 → Bool := fun x => ![x 0 || x 1, x 0 || x 1]

-- The rounds `{0}` and `{1}`, then empty rounds.
private def orRounds (i : ℕ) : Finset (Fin 2) := if i = 1 then {0} else if i = 2 then {1} else ∅

-- `orNet` has no input node.
private theorem inputNodes_orNet : inputNodes orNet = ∅ := by
  ext p
  simp only [mem_inputNodes, Finset.notMem_empty, iff_false, not_forall]
  fin_cases p
  · exact ⟨![false, true], by decide⟩
  · exact ⟨![true, false], by decide⟩

-- Pinning node `0` of `orNet` to off creates the fixed point `(0, 1)`, which is not periodic for
-- `orNet`.
example : IsFixedPt (pin orNet {0} ![false, false]) ![false, true] ∧
    ![false, true] ∉ periodicPts orNet := by
  refine ⟨by decide, ?_⟩
  rw [mem_periodicPts_iff_of_idem (G := orNet) (by decide)]
  decide

-- `{0}` and then `{1}`, followed by empty rounds, form an iterative pinning of `(0, 0)`.
private theorem isIterativePinning_orRounds :
    IsIterativePinning orNet ![false, false] orRounds := by
  rw [isIterativePinning_iff]
  intro i hi
  rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | h3
  · have hP : inputNodes orNet ∪ (Finset.Ico 1 1).biUnion orRounds = ∅ := by
      simp [inputNodes_orNet]
    rw [hP, isDistinguishingSet_iff_of_idem (G := pin orNet ∅ ![false, false]) (by decide)
      (by decide)]
    refine ⟨by decide, fun D hD => ?_⟩
    rw [isDistinguishingSet_iff_of_idem (G := pin orNet ∅ ![false, false]) (by decide)
      (by decide)] at hD
    revert D
    decide
  · have hP : inputNodes orNet ∪ (Finset.Ico 1 2).biUnion orRounds = {0} := by
      rw [inputNodes_orNet]
      decide
    rw [hP, isDistinguishingSet_iff_of_idem (G := pin orNet {0} ![false, false]) (by decide)
      (by decide)]
    refine ⟨by decide, fun D hD => ?_⟩
    rw [isDistinguishingSet_iff_of_idem (G := pin orNet {0} ![false, false]) (by decide)
      (by decide)] at hD
    revert D
    decide
  · have hP : inputNodes orNet ∪ (Finset.Ico 1 i).biUnion orRounds = Finset.univ := by
      ext j
      simp only [inputNodes_orNet, Finset.empty_union, Finset.mem_biUnion, Finset.mem_Ico,
        Finset.mem_univ, iff_true]
      fin_cases j
      · exact ⟨1, ⟨le_rfl, by omega⟩, by simp [orRounds]⟩
      · exact ⟨2, ⟨by omega, by omega⟩, by simp [orRounds]⟩
    have hw : orRounds i = ∅ := by
      rw [orRounds, ite_eq_right (show i ≠ 1 by omega), ite_eq_right (show i ≠ 2 by omega)]
    rw [hP, hw, isDistinguishingSet_iff_of_idem (G := pin orNet Finset.univ ![false, false])
      (by decide) (by decide)]
    exact ⟨by decide, fun D _ => by simp⟩

-- The size bounds of this iterative pinning give every control kernel of `(0, 0)` one or two
-- nodes.
example (K : Finset (Fin 2)) (hK : IsControlKernel orNet ![false, false] K) :
    1 ≤ K.card ∧ K.card ≤ 2 := by
  obtain ⟨-, -, hlow, hup⟩ := hK.card_bounds_of_isIterativePinning isIterativePinning_orRounds
  have h0 : (inputNodes orNet).card = 0 := by rw [inputNodes_orNet, Finset.card_empty]
  have h1 : (orRounds 1).card = 1 := by decide
  have h2 : ∑ i ∈ Finset.Icc 2 2, (orRounds i).card = 1 := by decide
  omega

-- Every control set of `(0, 0)` for `orNet` is the whole node set.
example (S : Finset (Fin 2)) (hS : IsControlSet orNet ![false, false] S) : S = Finset.univ := by
  have hidem : ∀ S : Finset (Fin 2), ∀ y,
      pin orNet S ![false, false] (pin orNet S ![false, false] y) =
        pin orNet S ![false, false] y := by
    decide
  have hreach : ∀ x : Fin 2 → Bool, (∀ i ∈ S, x i = ![false, false] i) →
      x = ![false, false] ∨ pin orNet S ![false, false] x = ![false, false] := by
    intro x hx
    obtain ⟨t, s, hts⟩ := hS.2 x hx
    rw [iterate_fixed (show orNet ![false, false] = ![false, false] by decide)] at hts
    rcases t with _ | t
    · exact Or.inl hts
    · exact Or.inr ((iterate_succ_of_idem (hidem S) t x).symm.trans hts)
  clear hS
  revert hreach
  revert S
  decide

end DomainsTest.Biology.Dynamics.ControlKernels
