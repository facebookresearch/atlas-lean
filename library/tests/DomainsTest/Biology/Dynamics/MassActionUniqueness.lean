/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.MassActionUniqueness

/-! # Tests for symbolic mass-action reconstruction -/

open WantedExt.Biology.MassActionUniquenessWanted
open MathlibExt.Biology.Dynamics.ComplexBalanced

namespace Biology.MassActionUniquenessTests

/-- Two reactions share a source but use distinct symbolic parameters. -/
private def sampleNetwork : ReactionNetwork (Fin 2) (Fin 2) where
  src _ s := if s = 0 then 1 else 0
  prod r s := if r = 0 then (if s = 0 then 0 else 1) else (if s = 0 then 2 else 0)

/-- Collected coefficients of conversion and growth reactions. -/
private noncomputable def sampleODE : SymbolicODE (Fin 2) (Fin 2) :=
  massActionCoefficients sampleNetwork id

private lemma sample_admissible : Admissible sampleNetwork id := by
  constructor
  · intro r heq
    have hs := congrFun heq 0
    change 1 = (if r = 0 then 0 else 2) at hs
    split_ifs at hs; omega
  · intro r t hrt
    exact congrArg Prod.fst hrt

-- Both parameter symbols survive collection despite identical reactants.
example : sampleODE (0, sampleNetwork.src 0) 0 = -1 ∧
    sampleODE (0, sampleNetwork.src 0) 1 = 1 ∧
    sampleODE (1, sampleNetwork.src 1) 0 = 1 ∧
    sampleODE (1, sampleNetwork.src 1) 1 = 0 := by
  simp [sampleODE, massActionCoefficients, Fin.sum_univ_two, sampleNetwork]

-- The reverse implication supplies coordinate feasibility from a realization.
private lemma sample_nonnegative :
    ∀ j ∈ sampleODE.support, ∀ s, 0 ≤ (j.2 s : ℤ) + sampleODE j s := by
  exact (massAction_unique_reconstruction.{0, 0, 0} sampleODE).1.mpr
    ⟨2, sampleNetwork, id, sample_admissible, rfl⟩

-- The forward implication constructs a finite realization.
example : ∃ (m : ℕ) (N : ReactionNetwork (Fin 2) (Fin m)) (label : Fin m → Fin 2),
    Admissible N label ∧ massActionCoefficients N label = sampleODE := by
  exact (massAction_unique_reconstruction.{0, 0, 0} sampleODE).1.mp sample_nonnegative

-- All three conclusions for the canonical network are exercised together.
example : Admissible (reconstructedNetwork sampleODE) (reconstructedLabel sampleODE) ∧
    massActionCoefficients (reconstructedNetwork sampleODE)
      (reconstructedLabel sampleODE) = sampleODE ∧
    ∀ (j : ↥sampleODE.support) s,
      ((reconstructedNetwork sampleODE).prod j s : ℤ) =
        (j.val.2 s : ℤ) + sampleODE j.val s := by
  exact (massAction_unique_reconstruction.{0, 0, 0} sampleODE).2.1 sample_nonnegative

-- Uniqueness preserves both reaction keys and complete product complexes.
example : ∃ e : Fin 2 ≃ ↥sampleODE.support, ∀ r,
    (e r).val = (r, sampleNetwork.src r) ∧
    sampleNetwork.prod r = (reconstructedNetwork sampleODE).prod (e r) := by
  exact (massAction_unique_reconstruction sampleODE).2.2
    (Fin 2) sampleNetwork id sample_admissible rfl

-- A second realization can only permute the two original reactions.
example (N : ReactionNetwork (Fin 2) (Fin 2)) (label : Fin 2 → Fin 2)
    (ha : Admissible N label) (hc : massActionCoefficients N label = sampleODE) :
    ∃ e : Fin 2 ≃ Fin 2, ∀ r,
      label r = e r ∧ N.src r = sampleNetwork.src (e r) ∧
      N.prod r = sampleNetwork.prod (e r) := by
  obtain ⟨e, he⟩ := (massAction_unique_reconstruction sampleODE).2.2
    (Fin 2) N label ha hc
  obtain ⟨f, hf⟩ := (massAction_unique_reconstruction sampleODE).2.2
    (Fin 2) sampleNetwork id sample_admissible rfl
  refine ⟨e.trans f.symm, fun r => ?_⟩
  have hk : (label r, N.src r) = (f.symm (e r), sampleNetwork.src (f.symm (e r))) := by
    exact (he r).1.symm.trans (by simpa using (hf (f.symm (e r))).1)
  refine ⟨congrArg Prod.fst hk, congrArg Prod.snd hk, ?_⟩
  change N.prod r = sampleNetwork.prod (f.symm (e r))
  exact (he r).2.trans (by simpa using (hf (f.symm (e r))).2.symm)

/-- A negative product coordinate at the zero reactant complex. -/
private noncomputable def impossibleODE : SymbolicODE (Fin 2) (Fin 1) :=
  Finsupp.single (0, fun _ => 0) (fun s => if s = 0 then -1 else 1)

-- The failed nonnegativity condition excludes every admissible realization.
example : ¬ ∃ (m : ℕ) (N : ReactionNetwork (Fin 2) (Fin m)) (label : Fin m → Fin 1),
    Admissible N label ∧ massActionCoefficients N label = impossibleODE := by
  intro hex
  have h := (massAction_unique_reconstruction.{0, 0, 0} impossibleODE).1.mpr hex
  have hj : (0, fun _ => 0) ∈ impossibleODE.support := by
    rw [Finsupp.mem_support_iff]
    intro hz
    have hs := congrFun hz 0
    simp [impossibleODE] at hs
  have hs := h (0, fun _ => 0) hj 0
  simp [impossibleODE] at hs

-- An empty alphabet admits the empty canonical realization.
example : Admissible (reconstructedNetwork (0 : SymbolicODE (Fin 2) (Fin 0)))
      (reconstructedLabel 0) ∧
    massActionCoefficients (reconstructedNetwork (0 : SymbolicODE (Fin 2) (Fin 0)))
      (reconstructedLabel 0) = 0 ∧
    ∀ (j : ↥(0 : SymbolicODE (Fin 2) (Fin 0)).support) s,
      ((reconstructedNetwork (0 : SymbolicODE (Fin 2) (Fin 0))).prod j s : ℤ) =
        (j.val.2 s : ℤ) + (0 : SymbolicODE (Fin 2) (Fin 0)) j.val s := by
  apply (massAction_unique_reconstruction.{0, 0, 0}
    (0 : SymbolicODE (Fin 2) (Fin 0))).2.1
  simp

end Biology.MassActionUniquenessTests
