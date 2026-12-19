/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.SiphonPersistence
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Consistency checks for a reversible two-species network

The reactions are `A → B` and `B → A`, with mass-action rates equal to the respective reactant
concentrations. The positive conserved vector is `(1, 1)`, and every siphon contains both species.
The siphon criterion supplies persistence, and the necessary condition supplies consistency.

Sources: D. Angeli, P. De Leenheer, E. D. Sontag, "A Petri net approach to the study of
persistence in chemical reaction networks", Math. Biosci. 210 (2007) 598–618, Sections 2–5,
Definitions of persistence, P-semiflow, T-semiflow and siphon, Theorems 1 and 2
(arXiv:q-bio/0608019).
-/

namespace DomainsTest.Biology.Biophysics.SiphonPersistence

open Filter Set
open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.SiphonPersistenceWanted
open WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted

private def network : ReactionNetwork Bool Bool :=
  ⟨fun r j => if j = r then 1 else 0, fun r j => if j = !r then 1 else 0⟩

private def rates (x : Bool → ℝ) (r : Bool) : ℝ := x r

private theorem admissible : IsAdmissibleRate network rates where
  analytic := ⟨univ, isOpen_univ, subset_univ _, fun r =>
    (ContinuousLinearMap.proj r : (Bool → ℝ) →L[ℝ] ℝ).analyticOnNhd univ⟩
  reactants := by
    intro r x y h
    exact h r (by simp [network])
  monotone := by
    intro r x _ j hj
    have h : j = r := by
      by_contra h
      simp [network, h] at hj
    subst j
    dsimp only [rates]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) r x).fderiv]
    simp
  zero_of_reactant_zero := by
    rintro r x _ ⟨j, hj, hx⟩
    have h : j = r := by
      by_contra h
      simp [network, h] at hj
    simpa [rates, h] using hx
  pos_of_reactants_pos := by
    intro r x _ h
    exact h r (by simp [network])

private theorem one_semiflow : IsPSemiflow network (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, ?_, ?_⟩
  · intro h
    exact one_ne_zero (congrFun h false)
  · intro r
    cases r <;> simp [stoich, network]

private theorem conservative : IsConservative network :=
  one_semiflow.isConservative network (fun _ => zero_lt_one)

private theorem siphon_contains (Z : Finset Bool) (hZ : IsSiphon network Z) :
    ∀ j, j ∈ Z := by
  obtain ⟨⟨i, hi⟩, hclosed⟩ := isSiphon_iff_reaction_closed.mp hZ
  have hother : (!i) ∈ Z := by
    obtain ⟨a, ha, hsrc⟩ := hclosed (!i) ⟨i, hi, by simp [network]⟩
    have h : a = !i := by
      by_contra h
      simp [network, h] at hsrc
    simpa [h] using ha
  intro j
  cases i <;> cases j <;> simp_all

private theorem persistent : IsPersistent network rates :=
  isPersistent_of_siphon network admissible conservative (fun Z hZ =>
    ⟨fun _ => 1, one_semiflow, fun j _ => siphon_contains Z hZ j⟩)

example : stoich network false false = -1 ∧ stoich network true false = 1 ∧
    stoich network false true = 1 ∧ stoich network true true = -1 := by
  simp [stoich, network]

example : IsSolution network rates (fun _ => 1) (fun _ _ => 1) := by
  refine ⟨rfl, fun t _ => ⟨fun _ => zero_le_one, ?_⟩⟩
  have hfield : field network rates (fun _ => 1) = 0 := by
    funext j
    cases j <;> simp [field, stoich, network, rates]
  rw [hfield]
  exact hasDerivWithinAt_const t _ _

example : IsConsistent network :=
  isConsistent_of_isPersistent network admissible conservative persistent

example : IsConsistent network := by
  refine ⟨fun _ => 1, fun _ => zero_lt_one, ?_⟩
  intro j
  cases j <;> simp [stoich, network]

example (v : Bool → ℝ) (hv : ∀ j, ∑ r, stoich network j r * v r = 0) :
    v false = v true := by
  have h := hv false
  simp [stoich, network] at h
  linarith

end DomainsTest.Biology.Biophysics.SiphonPersistence
