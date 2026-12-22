/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MutualExclusivity
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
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

private theorem poly_ae (m : ℕ) (p : MvPolynomial (Fin m) ℝ) (hp : p ≠ 0) :
    ∀ᵐ x ∂(volume : Measure (Fin m → ℝ)), eval x p ≠ 0 := by
  classical
  induction m with
  | zero =>
    rw [eq_C_of_isEmpty p] at hp ⊢
    exact Filter.Eventually.of_forall (fun x h => hp (by simpa using h))
  | succ m ih =>
    let q := finSuccEquiv ℝ m p
    have hq : q ≠ 0 := by simpa [q] using hp
    obtain ⟨i, hi⟩ : ∃ i, q.coeff i ≠ 0 := by
      by_contra h
      apply hq
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro j
      simpa using not_exists.mp h j
    have ha := ih (q.coeff i) hi
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    have hc : Continuous (fun z : ℝ × (Fin m → ℝ) => eval (e.symm z) p) :=
      (MvPolynomial.continuous_eval p).comp (by
        apply continuous_pi
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using continuous_fst
        · simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv_apply, Fin.insertNth_zero', Fin.cons_succ]
          fun_prop)
    have hm : MeasurableSet {z : ℝ × (Fin m → ℝ) | eval (e.symm z) p ≠ 0} :=
      (isClosed_eq hc continuous_const).measurableSet.compl
    have hz : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin m → ℝ))), eval (e.symm z) p ≠ 0 := by
      change ∀ᵐ z ∂((volume : Measure ℝ).prod volume), eval (e.symm z) p ≠ 0
      rw [Measure.ae_prod_iff_ae_ae hm, Measure.ae_ae_comm hm]
      filter_upwards [ha] with x hx
      have hqx : Polynomial.map (eval x) q ≠ 0 := by
        intro h
        have h' := congrArg (fun r : Polynomial ℝ => r.coeff i) h
        exact hx (by simpa using h')
      have hf := Polynomial.finite_setOfPred_isRoot hqx
      rw [ae_iff]
      simpa [Polynomial.IsRoot.def, eval_eq_eval_mv_eval', e, q,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_zero'] using hf.measure_zero (μ := volume)
    rw [← he.map_eq]
    exact (ae_map_iff he.measurable.aemeasurable
      (isClosed_eq (MvPolynomial.continuous_eval p) continuous_const).measurableSet.compl).2 hz

private noncomputable def polyD (m : ℕ) (p : MvPolynomial (Fin m) ℝ)
    (x : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ j, eval x (pderiv j p) • ContinuousLinearMap.proj j

private theorem poly_hasFDerivAt (m : ℕ) (p : MvPolynomial (Fin m) ℝ)
    (x : Fin m → ℝ) : HasFDerivAt (fun y => eval y p) (polyD m p x) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa [polyD, pderiv_C] using hasFDerivAt_const a x
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext y; simp
    · simp [polyD, add_smul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    convert hp.mul (hasFDerivAt_apply k x) using 1
    · ext y; simp
    · ext v
      simp [polyD, Pi.single_apply, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, apply_ite]
      ac_rfl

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
  simpa only [eval_rowPoly, rowProbabilityMap] using poly_hasFDerivAt 4 (rowPoly n k) θ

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
