/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RoulettePathLaw
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
import MathlibExt.Analysis.ODE.LinearDifferenceStability
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.Probability.RouletteScore
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

/-!
# Monte Carlo inversion of a matrix by a stopped random walk

Let `A` be a real square matrix indexed by a finite set of states `S`, with nonnegative entries
and every complex eigenvalue of absolute value less than `1`. Write each entry as
`A k l = p k l * v k l` with `p k l ≥ 0` and every row sum `∑ l, p k l < 1`, and put
`p_k = 1 - ∑ l, p k l`. The random walk that starts at `i`, stops at each state `k` it reaches
with probability `p_k` and otherwise moves to `l` with probability `p k l`, has the law of
completed paths `RussianRoulette.pathPMF` from `i`. The stop-state estimator of
`((1 - A)⁻¹) i j` pays `v i₀ i₁ * ⋯ * v iₘ₋₁ iₘ / p_j` when the walk stops at `iₘ = j` after the
route `i = i₀ → i₁ → ⋯ → iₘ`, and `0` when it stops at another state. This is the method of von
Neumann and Ulam as Forsythe and Leibler present it, with the urn game read as this walk.

## Main results

* `RussianRoulette.stopStateEstimator_unbiased`: under these hypotheses `1 - A` is invertible,
  the payment is integrable under the law of the walk's path, and its expectation is
  `((1 - A)⁻¹) i j`.

## Implementation notes

The payment is `listCompletedWeight` with the value factors `v` as the kernel and
`k ↦ (if k = j then p_j⁻¹ else 0)` as the factor at the final state. The law `pathPMF` takes a
bound `c < 1` on the row sums of the kernel; the statement uses the largest row sum, and the
law's values do not depend on the bound (`pathPMF_apply`).

The proof multiplies the path weight and the payment list by list: the product of two
completed-path weights is the completed-path weight of the products, so the expected payment
is the total path weight, from `i`, of the kernel `A` with the final factor `k ↦ [k = j]`
(Forsythe and Leibler's sum of `P_ρ V_ρ` over the routes from `i` to `j`). By
`tsum_listPathWeight_eq` that total is the sum over `n` of the masses of the paths with `n`
transitions, which are the entries `(A ^ n) i j` (`sum_survivalWeight_eq_pow_mulVec`), and the
Neumann series `Matrix.hasSum_pow_of_spectralRadius_lt_one` sums them to `((1 - A)⁻¹) i j`. The
nonnegativity of `A` makes every term nonnegative, which gives the integrability.

## References

* [G. E. Forsythe and R. A. Leibler, *Matrix inversion by a Monte Carlo method*][forsythe1950matrix]
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace RussianRoulette

/-- The product of two completed-path weights of a list is the completed-path weight, of the same
list, for the pointwise products of the final factors and of the kernels. -/
private theorem listCompletedWeight_mul {S : Type*} (q q' : S → ℝ) (Q Q' : S → S → ℝ)
    (l : List S) :
    listCompletedWeight q Q l * listCompletedWeight q' Q' l =
      listCompletedWeight (fun x => q x * q' x) (fun x y => Q x y * Q' x y) l := by
  induction l with
  | nil => simp [listCompletedWeight]
  | cons x t ih =>
      cases t with
      | nil => simp [listCompletedWeight]
      | cons y t =>
          simp only [listCompletedWeight] at ih ⊢
          rw [← ih]
          ring

/-- A completed-path weight is nonnegative when the final factor and the kernel are. -/
private theorem listCompletedWeight_nonneg {S : Type*} {q : S → ℝ} {Q : S → S → ℝ}
    (hq : ∀ x, 0 ≤ q x) (hQ : ∀ x y, 0 ≤ Q x y) (l : List S) :
    0 ≤ listCompletedWeight q Q l := by
  induction l with
  | nil => simp [listCompletedWeight]
  | cons x t ih =>
      cases t with
      | nil => exact hq x
      | cons y t => exact mul_nonneg (hQ x y) ih

/-- A path weight is never infinite. -/
private theorem listPathWeight_ne_top {S : Type*} [DecidableEq S] (q : S → ℝ) (Q : S → S → ℝ)
    (i : S) (l : List S) : listPathWeight q Q i l ≠ ⊤ := by
  cases l with
  | nil => simp [listPathWeight]
  | cons x t =>
      simp only [listPathWeight]
      split_ifs
      · exact ENNReal.ofReal_ne_top
      · exact ENNReal.zero_ne_top

/-- The stopped mass at level `n` from `i`, for a kernel `A` and the final factor that is `1`
at `j` and `0` elsewhere, is the entry `(A ^ n) i j`. -/
private theorem stoppedMass_ite_eq_pow_apply {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (i j : S) (n : ℕ) :
    stoppedMass (fun k => if k = j then (1 : ℝ) else 0) A i n = (A ^ n) i j := by
  have h := sum_survivalWeight_eq_pow_mulVec A (fun k => if k = j then (1 : ℝ) else 0) i n
  have hsum : stoppedMass (fun k => if k = j then (1 : ℝ) else 0) A i n =
      ∑ x : Fin (n + 1) → S, if x 0 = i then
        survivalWeight A x * (if x (Fin.last n) = j then (1 : ℝ) else 0) else 0 := by
    unfold stoppedMass completedWeight
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x 0 = i <;> by_cases hj : x (Fin.last n) = j <;> simp [hx, hj]
  rw [hsum, h]
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rfl

/-- **Stop-state random-walk estimates of $((I - A)^{-1})_{ij}$ are unbiased.** Let $S$ be a
finite set of states, such as $\{1, \dots, n\}$, and let $A = (a_{kl})_{k, l \in S}$ be a real
matrix with nonnegative entries whose eigenvalues, real or complex (the elements of the spectrum
of $A$ as a complex matrix), all have absolute value less than $1$. Let $p_{kl} \ge 0$ and
$v_{kl}$ ($k, l \in S$) be real numbers with $p_{kl} v_{kl} = a_{kl}$ for all $k, l$ and
$\sum_{l \in S} p_{kl} < 1$ for every $k$, and put $p_k = 1 - \sum_{l \in S} p_{kl}$. Fix states
$i$ and $j$. Let $\mu$ be the law of completed paths from $i$ for the stop probabilities $p_k$ and
the kernel $(p_{kl})$, formed with the bound $c = \max_{k} \sum_{l} p_{kl} < 1$ on the row sums of
the kernel: the probability mass function on lists of states that gives each list
$(i_0, i_1, \dots, i_m)$ with $i_0 = i$ the mass
$p_{i_0 i_1} p_{i_1 i_2} \cdots p_{i_{m-1} i_m} \, p_{i_m}$, and every other list, the empty list
included, the mass $0$. Let $G_{ij}$ be the function on lists with
$G_{ij}(i_0, \dots, i_m) = v_{i_0 i_1} v_{i_1 i_2} \cdots v_{i_{m-1} i_m} / p_j$ if $i_m = j$ (for
$m = 0$ the product is $1$), $G_{ij}(i_0, \dots, i_m) = 0$ if $i_m \ne j$, and $G_{ij} = 0$ on the
empty list. Then $I - A$ is invertible, where $I$ is the identity matrix, and, for every
σ-algebra on the lists of states in which each single list is measurable, $G_{ij}$ is integrable
with respect to $\mu$ and

$$\int G_{ij} \, d\mu = \bigl((I - A)^{-1}\bigr)_{ij}.$$

Source: [G. E. Forsythe and R. A. Leibler, *Matrix inversion by a Monte Carlo method*
(Theorem 1 and its proof, p. 128; condition (1), the expansion (2), the urn game and the payment,
pp. 127–128)][forsythe1950matrix], which is stated there for a matrix of order $n$ under the
condition (1) on its eigenvalues, without assuming that the entries of $A$ are nonnegative. -/
theorem stopStateEstimator_unbiased {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace (List S)] [MeasurableSingletonClass (List S)]
    (A : Matrix S S ℝ) (hA : ∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖z‖ < 1)
    (hA0 : ∀ k l, 0 ≤ A k l) (p v : S → S → ℝ) (hp : ∀ k l, 0 ≤ p k l)
    (hpv : ∀ k l, p k l * v k l = A k l) (hrow : ∀ k, ∑ l, p k l < 1) (i j : S) :
    let q : S → ℝ := fun k => 1 - ∑ l, p k l
    let μ : PMF (List S) :=
      pathPMF q p (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun k => ∑ l, p k l)
        ((Finset.sup'_lt_iff _).2 fun k _ => hrow k) hp (fun _ => sub_add_cancel 1 _)
        (fun k => Finset.le_sup' (fun k => ∑ l, p k l) (Finset.mem_univ k)) i
    let G : List S → ℝ := listCompletedWeight (fun k => if k = j then (q j)⁻¹ else 0) v
    IsUnit (1 - A) ∧ Integrable G μ.toMeasure ∧ ∫ l, G l ∂μ.toMeasure = (1 - A)⁻¹ i j := by
  intro q μ G
  -- The spectral radius of `A` is below one, which gives the Neumann series.
  have hρ : spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) < 1 :=
    (MathlibExt.Analysis.ODE.LinearDifferenceStability.spectralRadius_lt_one_iff_roots _).2
      fun z hz => hA z (Matrix.mem_spectrum_iff_isRoot_charpoly.2 hz)
  have hN : HasSum (fun n : ℕ => (A ^ n) i j) ((1 - A)⁻¹ i j) :=
    Pi.hasSum.1 (Pi.hasSum.1 (Matrix.hasSum_pow_of_spectralRadius_lt_one hρ) i) j
  have hpow : ∀ n : ℕ, 0 ≤ (A ^ n) i j := fun n => Matrix.pow_apply_nonneg hA0 n i j
  -- The final factor that is `1` at `j` and `0` elsewhere.
  set e : S → ℝ := fun k => if k = j then 1 else 0 with he
  have he0 : ∀ k, 0 ≤ e k := fun k => by
    simp only [e]
    split_ifs <;> norm_num
  have hq : ∀ k, 0 < q k := fun k => sub_pos.2 (hrow k)
  have hqrow : ∀ k, q k + ∑ l, p k l = 1 := fun k => sub_add_cancel 1 _
  -- List by list, the path weight times the payment is the path weight of `A` with factor `e`.
  have key : ∀ l : List S, (μ l).toReal * G l = (listPathWeight e A i l).toReal := by
    intro l
    have hμl : μ l = listPathWeight q p i l := pathPMF_apply _ _ _ _ _ _ _ i l
    rw [hμl]
    cases l with
    | nil => simp [listPathWeight]
    | cons x t =>
        simp only [listPathWeight]
        split_ifs with hx
        · rw [ENNReal.toReal_ofReal (listCompletedWeight_nonneg (fun k => (hq k).le) hp _),
            ENNReal.toReal_ofReal (listCompletedWeight_nonneg he0 hA0 _)]
          simp only [G]
          rw [listCompletedWeight_mul]
          congr 1
          · funext k
            simp only [e]
            split_ifs with hk
            · subst hk
              exact mul_inv_cancel₀ (hq k).ne'
            · exact mul_zero _
          · funext k l
            exact hpv k l
        · simp
  -- The total path weight of `A` with factor `e` is `((1 - A)⁻¹) i j`.
  have htot : ∑' l : List S, listPathWeight e A i l = ENNReal.ofReal ((1 - A)⁻¹ i j) := by
    rw [tsum_listPathWeight_eq e A he0 hA0 i]
    simp_rw [he, stoppedMass_ite_eq_pow_apply]
    rw [← ENNReal.ofReal_tsum_of_nonneg hpow hN.summable, hN.tsum_eq]
  -- The same identity with the absolute value of the payment, read in `ℝ≥0∞`.
  have hkey : ∀ l : List S, ‖G l‖ₑ * μ l = listPathWeight e A i l := by
    intro l
    have hμ : μ l = ENNReal.ofReal (μ l).toReal := (ENNReal.ofReal_toReal (μ.apply_ne_top l)).symm
    rw [Real.eNorm_eq_ofReal_abs, hμ, ← ENNReal.ofReal_mul (abs_nonneg _),
      ← abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ (μ l).toReal), ← abs_mul, mul_comm,
      key l, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (listPathWeight_ne_top e A i l)]
  have hint : Integrable G μ.toMeasure := by
    refine ⟨(measurable_of_countable G).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_countable']
    simp_rw [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _), hkey, htot]
    exact ENNReal.ofReal_lt_top
  refine ⟨Matrix.isUnit_one_sub_of_spectralRadius_lt_one hρ, hint, ?_⟩
  rw [PMF.integral_eq_tsum μ G hint]
  simp_rw [smul_eq_mul, key]
  rw [← ENNReal.tsum_toReal_eq (listPathWeight_ne_top e A i), htot,
    ENNReal.toReal_ofReal (hN.nonneg hpow)]

end RussianRoulette

end
