/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.TypedCherryStrongLaw

/-! These examples check the singular mean, almost-sure recovery, and fluctuation regimes. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open WantedExt.Biology.TypedCherryStrongLawWanted

private def flipLaw (i : Fin 2) (s : Sym2 (Fin 2)) : ℝ :=
  if s = (if i = 0 then s(1, 1) else s(0, 1)) then 1 else 0

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → Ω → unitInterval × unitInterval) (hW : iIndepFun W P)
    (hunif : ∀ n, HasLaw (W n) volume P) (i₀ : Fin 2) {n : ℕ} (hn : 3 ≤ n) :
    ∫ ω, ((leafTypes (typedERMTree flipLaw i₀ W n ω)).count 0 : ℝ) ∂P = n / 3 := by
  have hq i s : 0 ≤ flipLaw i s := by unfold flipLaw; split_ifs <;> norm_num
  have hsum i : ∑ s, flipLaw i s = 1 := by classical simp [flipLaw]
  have hc₁ : 2 * flipLaw 0 s(0, 0) + flipLaw 0 s(0, 1) = 0 := by norm_num [flipLaw, Sym2.eq_iff]
  have hc₂ : 2 * flipLaw 1 s(0, 0) + flipLaw 1 s(0, 1) = 1 := by norm_num [flipLaw, Sym2.eq_iff]
  have h := expected_type_zero_leaves P W hW hunif flipLaw hq hsum i₀
  dsimp only at h
  rw [hc₁, hc₂] at h
  have H := h (by norm_num) (by norm_num) n hn
  norm_num at H
  exact H

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → Ω → unitInterval × unitInterval) (hW : iIndepFun W P)
    (hunif : ∀ n, HasLaw (W n) volume P) (q : Fin 2 → Sym2 (Fin 2) → ℝ)
    (hq : ∀ i s, 0 ≤ q i s) (hsum : ∀ i, ∑ s, q i s = 1) (hcomm : CherriesCommunicate q)
    (i₀ : Fin 2) : ∀ᵐ ω ∂P, Tendsto (fun n =>
      (cherryCount (typedERMTree q i₀ W n ω) 1 s(0, 1) : ℝ) /
        ∑ s, (cherryCount (typedERMTree q i₀ W n ω) 1 s : ℝ)) atTop (𝓝 (q 1 s(0, 1))) := by
  filter_upwards [cherry_density_and_recovery P W hW hunif q hq hsum i₀ hcomm] with ω hω
  exact hω.2 1 s(0, 1)

-- The leaf and cherry diagonal factors vanish at size two in this resonant case, but
-- a leaf perturbation still changes the expected number of mixed cherries.
example (q : Fin 2 → Sym2 (Fin 2) → ℝ) (hρ : leafExponent q = -2) :
    fluctuationWeight q 2 3 none none = 0 ∧
      fluctuationWeight q 2 3 (some (.inl (0, s(0, 1)))) none = q 0 s(0, 1) / 2 := by
  have he : fluctuationWeight q 2 2 = 1 := by rw [fluctuationWeight]; simp
  rw [fluctuationWeight, he]; norm_num [typedDriftMatrix, Matrix.one_apply, hρ, div_eq_inv_mul]

-- At the critical difference it is the log-corrected normalization that has a Gaussian limit.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → Ω → unitInterval × unitInterval) (hw : iIndepFun W P)
    (hunif : ∀ n, HasLaw (W n) volume P) (q : Fin 2 → Sym2 (Fin 2) → ℝ)
    (hq : ∀ i s, 0 ≤ q i s) (hs : ∀ i, ∑ s, q i s = 1) (h₀ : q 0 s(0, 0) ≠ 1)
    (h₁ : q 1 s(1, 1) ≠ 1) (i₀ : Fin 2) (hc : CherriesCommunicate q)
    (hδ : 2 * q 0 s(0, 0) + q 0 s(0, 1) - (2 * q 1 s(0, 0) + q 1 s(0, 1)) = 3 / 2) :
    ∃ S, TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt (n * Real.log n))⁻¹ •
        (countVector (typedERMTree q i₀ W n ω) - (n : ℝ) • countLimit q))
      atTop id (fun _ => P) (multivariateGaussian 0 S) ∧ Matrix.PosSemidef S :=
  ((strong_law_typed_cherries P W hw hunif q hq hs h₀ h₁ i₀).2.2.1 hc (by linarith)).2 hδ

-- Both row probabilities are strictly positive in every cell at this critical parameter.
private noncomputable def criticalLaw (i : Fin 2) (s : Sym2 (Fin 2)) : ℝ :=
  (if s = s(i, i) then 3 / 4 else 0) + 1 / 12

example : (∀ i, ∑ s, criticalLaw i s = 1) ∧ CherriesCommunicate criticalLaw ∧
    leafExponent criticalLaw = 1 / 2 := by
  have hpos (i s) : 0 < criticalLaw i s := by unfold criticalLaw; split <;> norm_num
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have hcard : Fintype.card (Sym2 (Fin 2)) = 3 := by decide
    norm_num [criticalLaw, Finset.sum_add_distrib, hcard]
  · rintro ⟨i, s⟩ ⟨j, t⟩
    induction s using Sym2.ind with
    | h a b =>
      apply Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (b := (a, s(0, 1))) ⟨Sym2.mem_mk_left a b, hpos ..⟩)
      exact ⟨by fin_cases j <;> simp, hpos ..⟩
  · norm_num [leafExponent, criticalLaw, Sym2.eq_iff]
