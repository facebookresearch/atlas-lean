/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file (`poly_ae`) are adapted from:

`library/MathlibExt/MeasureTheory/Polynomial.lean`:
Copyright 2026 Anthropic, PBC.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import Domains.Biology.CancerGenomics.MutualExclusivity
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import MathlibExt.Analysis.Calculus.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega



/-!
# Generic local identifiability of the mutual exclusivity model

For `n ≥ 4`, the derivative of `rowProbabilityMap n` is injective at almost every point
of the open parameter cube. The proof represents the Jacobian rows `0, 1, n - 1, n`
by polynomials, proves that their determinant is nonzero using an explicit witness,
and shows that the zero set of a nonzero real polynomial has Lebesgue measure zero.

## References

* E. Szczurek and N. Beerenwinkel, *Modeling mutual exclusivity of cancer mutations*, PLoS
  Computational Biology 10 (2014), e1003503, <https://doi.org/10.1371/journal.pcbi.1003503>,
  Results ("Modeling and testing for mutual exclusivity", Proposition 1) and Text S1
  ("Identifiability of the mutual exclusivity model").
-/

open MeasureTheory MvPolynomial
open Domains.Biology.CancerGenomics.MutualExclusivity

@[expose] public section

namespace Domains.Biology.CancerGenomics.MutualExclusivityRowProbabilityMapFderivInjectiveAe

/-- A nonzero real polynomial `p` in `m` variables is nonzero at Lebesgue-almost every point.
The proof is by induction on `m`: for almost every value of the other variables, `p` is a
nonzero polynomial in the first variable alone, so it has finitely many roots.
Adapted from the proof of `MvPolynomial.measure_setOf_eval_eq_zero_of_ne_zero` in
`MathlibExt.MeasureTheory.Polynomial`. -/
private theorem poly_ae (m : ℕ) (p : MvPolynomial (Fin m) ℝ) (hp : p ≠ 0) :
    ∀ᵐ x ∂(volume : Measure (Fin m → ℝ)), eval x p ≠ 0 := by
  induction m with
  | zero =>
    refine ae_of_all _ fun x hx => hp ?_
    rw [eq_C_of_isEmpty p, eval_C] at hx
    rw [eq_C_of_isEmpty p, hx, C_0]
  | succ m ih =>
    have hP : finSuccEquiv ℝ m p ≠ 0 := by simpa using hp
    have hm : MeasurableSet {z : ℝ × (Fin m → ℝ) | eval (Fin.cons z.1 z.2) p ≠ 0} :=
      (isOpen_ne.preimage ((continuous_eval p).comp
        (continuous_fst.finCons continuous_snd))).measurableSet
    have key : ∀ᵐ z : ℝ × (Fin m → ℝ), eval (Fin.cons z.1 z.2) p ≠ 0 := by
      refine (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr ?_)
      filter_upwards [ih _ (Polynomial.leadingCoeff_ne_zero.mpr hP)] with y hy
      have hQ : (finSuccEquiv ℝ m p).map (eval y) ≠ 0 := fun h => hy (by
        simpa using congrArg (fun q => q.coeff (finSuccEquiv ℝ m p).natDegree) h)
      simpa [ae_iff, eval_eq_eval_mv_eval'] using
        (Polynomial.finite_setOfPred_isRoot hQ).measure_zero volume
    filter_upwards [(volume_preserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => ℝ) 0).quasiMeasurePreserving.ae key] with x hx
    simpa using hx

private noncomputable def polyD (m : ℕ) (p : MvPolynomial (Fin m) ℝ)
    (x : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ j, eval x (pderiv j p) • ContinuousLinearMap.proj j

private noncomputable def rowPoly (n k : ℕ) : MvPolynomial (Fin 4) ℝ :=
  let d := X 1 * (1 - X 3) + (1 - X 1) * X 2
  (1 - X 0) * X 2 ^ k * (1 - X 2) ^ (n - k) +
    X 0 * C ((n : ℝ)⁻¹) *
      (C (k : ℝ) * (1 - X 3) * d ^ (k - 1) * (1 - d) ^ (n - k) +
       C ((n - k : ℕ) : ℝ) * X 3 * d ^ k * (1 - d) ^ (n - k - 1))

private theorem eval_rowPoly (n k : ℕ) (x : Fin 4 → ℝ) :
    eval x (rowPoly n k) = rowCountLikelihood (x 0) (x 1) (x 2) (x 3) n k := by
  simp [rowPoly, rowCountLikelihood, nonExclusiveObservedProb, div_eq_mul_inv]

private def rowIndex (n : ℕ) : Fin 4 → ℕ := ![0, 1, n - 1, n]

private noncomputable def jacPoly (n : ℕ) : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℝ) :=
  fun i j => pderiv j (rowPoly n (rowIndex n i))

private noncomputable def witness : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, -1]

private theorem witness_jac (m : ℕ) :
    (jacPoly (m + 4)).map (eval witness) =
    !![-1, 0, -(m + 4 : ℝ) / 2, 0;
        0, 0, 1 / 2, 0;
        -1 / (m + 4 : ℝ), -3 * (m + 3 : ℝ) / (m + 4 : ℝ),
          -3 * (m + 3 : ℝ) / (4 * (m + 4 : ℝ)), (3 * (m + 4 : ℝ) - 1) / (4 * (m + 4 : ℝ));
        2, 2 * (m + 3 : ℝ), (m + 3 : ℝ) / 2, -(m + 4 : ℝ) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacPoly, rowIndex, rowPoly, witness, pow_add, Nat.cast_add, Matrix.map_apply]
  all_goals field_simp
  all_goals ring_nf
  all_goals simp

private theorem witness_det (m : ℕ) :
    Matrix.det ((jacPoly (m + 4)).map (eval witness)) =
      (m + 3 : ℝ) / (4 * (m + 4 : ℝ)) := by
  rw [witness_jac, Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  field_simp
  ring

private theorem detPoly_ne (n : ℕ) (hn : 4 ≤ n) : Matrix.det (jacPoly n) ≠ 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hm
  subst n
  intro h
  have he := congrArg (eval witness) h
  rw [RingHom.map_det] at he
  change Matrix.det ((jacPoly (m + 4)).map (eval witness)) = 0 at he
  rw [witness_det] at he
  have hp : (0 : ℝ) < (m + 3 : ℝ) := by positivity
  have hq : (0 : ℝ) < 4 * (m + 4 : ℝ) := by positivity
  exact (ne_of_gt (div_pos hp hq)) (by simpa using he)

private theorem row_hasFDerivAt (n : ℕ) (θ : Fin 4 → ℝ) :
    HasFDerivAt (rowProbabilityMap n)
      (ContinuousLinearMap.pi (fun k : Fin (n + 1) => polyD 4 (rowPoly n k) θ)) θ := by
  apply hasFDerivAt_pi.mpr
  intro k
  simpa only [eval_rowPoly, rowProbabilityMap, polyD] using
    MvPolynomial.hasFDerivAt_eval (rowPoly n k) θ

private theorem selected_fderiv (n : ℕ) (hn : 4 ≤ n) (θ v : Fin 4 → ℝ) (i : Fin 4) :
    ((jacPoly n).map (eval θ)).mulVec v i =
      fderiv ℝ (rowProbabilityMap n) θ v
        ⟨rowIndex n i, by fin_cases i <;> simp [rowIndex]; omega⟩ := by
  rw [(row_hasFDerivAt n θ).fderiv]
  simp [Matrix.mulVec, dotProduct, jacPoly, polyD, Matrix.map_apply]

/-- **Generic local identifiability of the mutual exclusivity model** (Szczurek and
Beerenwinkel, Proposition 1). For a pattern of `n ≥ 4` genes, at almost every parameter point
`θ = (γ, δ, α, β)` (`θ 0 = γ`, `θ 1 = δ`, `θ 2 = α`, `θ 3 = β`) of the open cube `(0, 1)⁴`, for
Lebesgue measure, the derivative at `θ` of the map `θ ↦ (p₀, …, pₙ)` sending the parameters to
the row-count likelihoods (`rowProbabilityMap`) is injective: the Jacobian matrix of partial
derivatives `∂pₖ/∂θⱼ` has full rank `4`. Since `pₖ` is the probability of every observed row with
`k` ones (`rowLikelihood_eq_rowCountLikelihood`), the four parameters are then locally
identifiable from the distribution of the data at generic parameter values. This is the form of
identifiability that the source's proof establishes, from the Jacobian's rows for
`k = 0, 1, n - 1, n`. The statement takes `n ≥ 4`: the `n + 1` row-count likelihoods satisfy the
linear relation `∑ₖ C(n, k) pₖ = 1` (`sum_choose_mul_rowCountLikelihood`), so the Jacobian has
rank at most `n`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Results,
Proposition 1, and Text S1, "Identifiability of the mutual exclusivity model". -/
public theorem rowProbabilityMap_fderiv_injective_ae (n : ℕ) (hn : 4 ≤ n) :
    ∀ᵐ θ ∂(volume : Measure (Fin 4 → ℝ)), (∀ j, θ j ∈ Set.Ioo (0 : ℝ) 1) →
      Function.Injective (fderiv ℝ (rowProbabilityMap n) θ) := by
  filter_upwards [poly_ae 4 (Matrix.det (jacPoly n)) (detPoly_ne n hn)] with θ hθ
  intro _hcube v w hvw
  have hd : Matrix.det ((jacPoly n).map (eval θ)) ≠ 0 := by
    rw [RingHom.map_det] at hθ
    exact hθ
  apply Matrix.mulVec_injective_of_det_ne_zero hd
  funext i
  rw [selected_fderiv n hn θ v i, selected_fderiv n hn θ w i, hvw]

end Domains.Biology.CancerGenomics.MutualExclusivityRowProbabilityMapFderivInjectiveAe
