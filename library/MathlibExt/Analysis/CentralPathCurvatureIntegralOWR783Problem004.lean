/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import MathlibExt.Analysis.Convex.LinearProgrammingCentralPath
public import
  MathlibExt.Analysis.CentralPathCurvatureIntegralOWR783Problem004CurvatureIntegralBoundedByAHolds

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curvature integral of the linear programming central path

`curvatureIntegralBigO_holds` proves the Monteiro–Tsuchiya bound
`O(n^{7/2} log(χ̄*_A + n))` on the curvature integral of a strictly feasible primal-dual
linear program with a full row rank constraint matrix.

The proof bounds circuit coefficients using `chiBar`. For a fixed starting parameter,
each pair of primal and slack coordinates determines a scale. The curvature decays away
from these scales, giving an integrable upper bound on the remaining path. Sending the
starting parameter to zero and taking the infimum over positive diagonal scalings gives
the estimate in `curvatureIntegralBigO` with `chiBarStar`.


## Attribution
Source: Oberwolfach Report 2/2005, Optimization and Applications (Oberwolfach, 2005), DOI
10.4171/OWR/2005/02, pp. 121-124 (T. Tsuchiya, joint with R. D. C. Monteiro). UnsolvedMath record
UM-30000172 (`OWR-783-004`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The report's standing assumption is that both programs have interior feasible solutions; `χ̄_A = max
{‖G⁻¹A‖ : G an m × m nonsingular submatrix of A}` presupposes that `A` has full row rank, which the
resolving paper assumes (A.1, A.2). Norms are Euclidean (operator norm: Mathlib's L2 operator norm
on matrices). The UnsolvedMath record writes `κ(ν) = ‖ν ẋ(ν) ∘ ṡ(ν)‖₁^{1/2}` with the `ℓ¹` norm, but
the report itself writes `κ(ν) = ‖ν ẋ(ν) ṡ(ν)‖^{1/2}` (p. 123) with the norm `‖·‖` of its `2`-norm
neighbourhood `N(β)` (p. 122), and Monteiro–Tsuchiya, who prove the bound for this `κ`, fix the
notation in §1, using ‖ · ‖ for the Euclidean norm and ‖ · ‖∞ for the infinity norm. With the `ℓ¹`
norm their theorem would give only `O(n^{3.75} log(χ̄*_A + n))`, since `‖v‖₁ ≤ √n ‖v‖₂`. `ẋ ṡ` is
the componentwise product and dots are derivatives in `ν`. The central path is given as any
functions `x, y, s` satisfying `x ∘ s = ν 1, Ax = b, Aᵀy + s = c, x, s > 0` for all `ν > 0` (the
solution is unique, so these are the central path). `F(∞, 0)` is the Lebesgue integral over `(0, ∞)`
of the nonnegative integrand taken in `ℝ≥0∞`, so no finiteness is assumed; `O(·)` is an absolute
constant `C`. The first question (a bound depending only on `A`) and the conjectured bound are
separate targets; the second implies the first.
-/

@[expose] public section

namespace MathlibExt.Analysis.CentralPathCurvatureIntegralOWR783Problem004Wanted

open MathlibExt.Analysis.LPBarrier (IsCentralPathPoint StandingAssumptions)

open MeasureTheory Set Matrix

open scoped Matrix.Norms.L2Operator in
/-- The condition number `χ̄_A`: the supremum (Mathlib's real `sSup`) of `‖G⁻¹ A‖` over the
nonsingular `m × m` submatrices `G` of `A`, with the operator norm induced by the Euclidean norms;
the submatrix `G` consists of the columns of `A` listed by an injection `J : Fin m ↪ Fin n`. There
are finitely many such `G`, so when `A` has full row rank `m` (at least one `G` is nonsingular) this
is the maximum of the Oberwolfach report's definition (Monteiro–Tsuchiya, Prop. 2.3(b)). When no `G`
is nonsingular, for example for the zero matrix with `m ≥ 1`, the set is empty and the value is `0`
by Mathlib's convention, not a classical condition number. -/
noncomputable def chiBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup {r | ∃ J : Fin m ↪ Fin n, IsUnit (A.submatrix id J).det ∧ r = ‖(A.submatrix id J)⁻¹ * A‖}

/-- The scaling-invariant condition number `χ̄*_A = inf {χ̄_{AD} : D positive diagonal}`. -/
noncomputable def chiBarStar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sInf {r | ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ r = chiBar (A * Matrix.diagonal d)}

/-- Second, more specific question (the conjecture of the report): there is an absolute constant
`C > 0` such that for all `A ∈ ℝ^{m×n}`, `b`, `c` satisfying the standing assumptions
(`rank A = m`, strictly feasible primal and dual), with `(x(ν), y(ν), s(ν))` the central path of
`min cᵀx`, `Ax = b`, `x ≥ 0`, `κ(ν) = ‖ν ẋ(ν) ∘ ṡ(ν)‖₂^{1/2}` its curvature,
`F(∞, 0) = ∫₀^∞ κ(ν)/ν dν` and `χ̄*_A = inf {χ̄_{AD} : D positive diagonal}`, we have
`F(∞, 0) ≤ C n^{3.5} log(χ̄*_A + n)`, i.e. `F(∞, 0) = O(n^{3.5} log(χ̄*_A + n))`. -/
def curvatureIntegralBigO : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ),
    StandingAssumptions A b c → ∀ (x s : ℝ → Fin n → ℝ) (y : ℝ → Fin m → ℝ),
      (∀ ν, 0 < ν → IsCentralPathPoint A b c ν (x ν) (y ν) (s ν)) →
        ∫⁻ ν in Ioi (0 : ℝ), ENNReal.ofReal (curvature x s ν / ν) ≤
          ENNReal.ofReal (C * (n : ℝ) ^ (7 / 2 : ℝ) * Real.log (chiBarStar A + n))

/- Primal displacements lie in the kernel of the constraint matrix, while slack
displacements are orthogonal to it. The corresponding derivative identity controls
the sum of squares of the normalized velocities. -/

private lemma centralPath_orthogonal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {t u : ℝ}
    {x x' s s' : Fin n → ℝ} {y y' : Fin m → ℝ}
    (h : IsCentralPathPoint A b c t x y s) (h' : IsCentralPathPoint A b c u x' y' s') :
    (x' - x) ⬝ᵥ (s' - s) = 0 := by
  have hs : s' - s = Aᵀ *ᵥ (y - y') := by
    rw [mulVec_sub]
    rw [eq_sub_of_add_eq h.2.2.1, eq_sub_of_add_eq h'.2.2.1]
    abel
  rw [hs, dotProduct_transpose_mulVec, mulVec_sub, h.2.1, h'.2.1, sub_self,
    dotProduct_zero]

private lemma centralPath_crossGap {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {t u : ℝ}
    {x x' s s' : Fin n → ℝ} {y y' : Fin m → ℝ}
    (h : IsCentralPathPoint A b c t x y s) (h' : IsCentralPathPoint A b c u x' y' s') :
    x' ⬝ᵥ s + x ⬝ᵥ s' = (n : ℝ) * (t + u) := by
  have hx : x ⬝ᵥ s = (n : ℝ) * t := by
    simp [dotProduct, h.1]
  have hx' : x' ⬝ᵥ s' = (n : ℝ) * u := by
    simp [dotProduct, h'.1]
  have horth := centralPath_orthogonal h h'
  simp only [sub_dotProduct, dotProduct_sub, hx, hx'] at horth
  linarith only [horth]

private lemma path_deriv_eq {ι : Type*} [Fintype ι]
    {f : ℝ → ι → ℝ} {t : ℝ} (ht : 0 < t) (hf : DifferentiableAt ℝ f t)
    (w : ι → ℝ) (k : ℝ) (h : ∀ r, 0 < r → w ⬝ᵥ f r = k) :
    w ⬝ᵥ deriv f t = 0 := by
  have hsum : HasDerivAt (fun r ↦ w ⬝ᵥ f r) (w ⬝ᵥ deriv f t) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.mp hf.hasDerivAt j).const_mul (w j)
  exact (hsum.congr_of_eventuallyEq (f₁ := fun _ ↦ k) (by
    filter_upwards [lt_mem_nhds ht] with r hr using (h r hr).symm)).unique
      (hasDerivAt_const _ _)

private lemma path_deriv_identities {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {x s : ℝ → Fin n → ℝ} {y : ℝ → Fin m → ℝ}
    (h : ∀ t, 0 < t → IsCentralPathPoint A b c t (x t) (y t) (s t))
    {t : ℝ} (ht : 0 < t) (hx : DifferentiableAt ℝ x t) (hs : DifferentiableAt ℝ s t) :
    A *ᵥ deriv x t = 0 ∧
    (∀ p, A *ᵥ p = 0 → p ⬝ᵥ deriv s t = 0) ∧
    ∀ i, s t i * deriv x t i + x t i * deriv s t i = 1 := by
  refine ⟨funext fun i ↦ path_deriv_eq ht hx (A i) (b i)
    (fun r hr ↦ congrFun (h r hr).2.1 i), fun p hp ↦ ?_, fun i ↦ ?_⟩
  · refine path_deriv_eq ht hs p (p ⬝ᵥ c) fun r hr ↦ ?_
    rw [← (h r hr).2.2.1, dotProduct_add, dotProduct_transpose_mulVec,
      hp, dotProduct_zero, zero_add]
  · have hm := (hasDerivAt_pi.mp hx.hasDerivAt i).mul (hasDerivAt_pi.mp hs.hasDerivAt i)
    rw [mul_comm (s t i)]
    exact (hm.congr_of_eventuallyEq (f₁ := id) (by
      filter_upwards [lt_mem_nhds ht] with r hr using ((h r hr).1 i).symm)).unique
        (hasDerivAt_id t)

private lemma curvature_pow_four {n : ℕ} (x s : ℝ → Fin n → ℝ) (t : ℝ) :
    curvature x s t ^ 4 = ∑ i, (t * deriv x t i * deriv s t i) ^ 2 := by
  unfold curvature
  rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma normalized_deriv_energy {n : ℕ} {x s p q : Fin n → ℝ} {t : ℝ}
    (h : ∀ i, x i * s i = t) (ho : p ⬝ᵥ q = 0)
    (hd : ∀ i, s i * p i + x i * q i = 1) :
    (∑ i, (s i * p i) * (x i * q i)) = 0 ∧
    (∑ i, (s i * p i) ^ 2) + (∑ i, (x i * q i) ^ 2) = n := by
  have he (i) : (s i * p i) * (x i * q i) = t * (p i * q i) := by
    calc
      _ = (x i * s i) * (p i * q i) := by ring
      _ = _ := by rw [h i]
  have hz : ∑ i, (s i * p i) * (x i * q i) = 0 := by
    simp only [he, ← Finset.mul_sum]
    change t * (p ⬝ᵥ q) = 0
    rw [ho, mul_zero]
  refine ⟨hz, ?_⟩
  have hone (i) : (s i * p i) ^ 2 + (x i * q i) ^ 2 + 2 * ((s i * p i) * (x i * q i)) = 1 := by
    calc
      _ = (s i * p i + x i * q i) ^ 2 := by ring
      _ = 1 := by rw [hd i]; norm_num
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    using congrArg (fun f : Fin n → ℝ ↦ ∑ i, f i) (funext hone)

private lemma curvature_le_sqrt_card {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {x s : ℝ → Fin n → ℝ} {y : ℝ → Fin m → ℝ}
    (h : ∀ t, 0 < t → IsCentralPathPoint A b c t (x t) (y t) (s t))
    {t : ℝ} (ht : 0 < t) : curvature x s t ≤ Real.sqrt n := by
  by_cases hx : DifferentiableAt ℝ x t
  · by_cases hs : DifferentiableAt ℝ s t
    · obtain ⟨hp, hq, hd⟩ := path_deriv_identities h ht hx hs
      let a (i : Fin n) := s t i * deriv x t i
      let z (i : Fin n) := x t i * deriv s t i
      have he : (∑ i, a i ^ 2) + (∑ i, z i ^ 2) = n :=
        (normalized_deriv_energy (h t ht).1 (hq _ hp) hd).2
      have ha : (∑ i, a i ^ 2) ≤ n :=
        le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) he.le
      have hz : (∑ i, z i ^ 2) ≤ n :=
        le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) he.le
      unfold curvature
      apply Real.sqrt_le_sqrt
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc
        _ = ∑ i, a i ^ 2 * z i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          calc
            _ = ((x t i * s t i) * deriv x t i * deriv s t i) ^ 2 := by rw [(h t ht).1 i]
            _ = _ := by dsimp [a, z]; ring
        _ ≤ (∑ i, a i ^ 2) * (∑ i, z i ^ 2) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) hi) (sq_nonneg _)
        _ ≤ (n : ℝ) ^ 2 := by
          rw [sq]
          exact mul_le_mul ha hz (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    · simp [curvature, deriv_zero_of_not_differentiableAt hs]
  · simp [curvature, deriv_zero_of_not_differentiableAt hx]

private lemma deriv_mulCoordinates {n : ℕ} (d : Fin n → ℝ)
    (hd : ∀ i, d i ≠ 0) (f : ℝ → Fin n → ℝ) (t : ℝ) :
    deriv (fun u i ↦ d i * f u i) t = fun i ↦ d i * deriv f t i := by
  let g (u : ℝ) (i : Fin n) := d i * f u i
  have hmap {F : ℝ → Fin n → ℝ} {F' : Fin n → ℝ} (w : Fin n → ℝ)
      (hF : HasDerivAt F F' t) :
      HasDerivAt (fun u i ↦ w i * F u i) (fun i ↦ w i * F' i) t :=
    hasDerivAt_pi.mpr fun i ↦ (hasDerivAt_pi.mp hF i).const_mul (w i)
  by_cases hf : DifferentiableAt ℝ f t
  · exact (hmap d hf.hasDerivAt).deriv
  · have hg : ¬DifferentiableAt ℝ g t := by
      intro hg
      apply hf
      have hh := (hmap (fun i ↦ (d i)⁻¹) hg.hasDerivAt).differentiableAt
      simpa only [g, inv_mul_cancel_left₀ (hd _)] using hh
    change deriv g t = _
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hf]
    ext i
    simp

private lemma curvature_diagonalScale {n : ℕ} (d : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (x s : ℝ → Fin n → ℝ) (t : ℝ) :
    curvature (fun u i ↦ (d i)⁻¹ * x u i) (fun u i ↦ d i * s u i) t =
      curvature x s t := by
  unfold curvature
  rw [deriv_mulCoordinates _ (fun i ↦ inv_ne_zero (hd i).ne'),
    deriv_mulCoordinates _ (fun i ↦ (hd i).ne')]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  dsimp
  congr 1
  field_simp [(hd i).ne']

private lemma centralPoint_diagonalScale {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c x s : Fin n → ℝ} {y : Fin m → ℝ} {t : ℝ}
    (h : IsCentralPathPoint A b c t x y s) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    IsCentralPathPoint (A * diagonal d) b (fun i ↦ d i * c i) t
      (fun i ↦ (d i)⁻¹ * x i) y (fun i ↦ d i * s i) := by
  refine ⟨fun i ↦ ?_, ?_, ?_, fun i ↦ mul_pos (inv_pos.mpr (hd i)) (h.2.2.2.1 i),
    fun i ↦ mul_pos (hd i) (h.2.2.2.2 i)⟩
  · calc
      _ = x i * s i := by field_simp [(hd i).ne']
      _ = t := h.1 i
  · rw [← mulVec_mulVec, ← h.2.1]
    congr 1
    ext i
    simp [mulVec_diagonal, (hd i).ne']
  · rw [transpose_mul, diagonal_transpose, ← mulVec_mulVec (M := diagonal d)]
    ext i
    rw [Pi.add_apply, mulVec_diagonal, ← mul_add]
    exact congrArg (d i * ·) (congrFun h.2.2.1 i)

open scoped Matrix.Norms.L2Operator in
private lemma entry_le_chiBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Fin m ↪ Fin n) (hJ : IsUnit (A.submatrix id J).det) (i : Fin m) (j : Fin n) :
    |((A.submatrix id J)⁻¹ * A) i j| ≤ chiBar A := by
  classical
  let B := (A.submatrix id J)⁻¹ * A
  let v : EuclideanSpace ℝ (Fin n) := PiLp.single 2 j 1
  have hn : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have he : (EuclideanSpace.equiv (Fin m) ℝ).symm (B *ᵥ v) i = B i j := by
    simp [v]
  have hentry := PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin m) ℝ).symm (B *ᵥ v)) i
  rw [he, Real.norm_eq_abs] at hentry
  refine hentry.trans ((B.l2_opNorm_mulVec v).trans ?_)
  rw [hn, mul_one]
  apply le_csSup
  · refine (Set.finite_range fun E : Fin m ↪ Fin n ↦ ‖(A.submatrix id E)⁻¹ * A‖).bddAbove.mono ?_
    rintro _ ⟨E, _, rfl⟩
    exact ⟨E, rfl⟩
  · exact ⟨J, hJ, rfl⟩

private lemma exists_columnBasis {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hr : A.rank = m) {S : Set (Fin n)} (hS : LinearIndepOn ℝ A.col S) :
    ∃ J : Fin m ↪ Fin n, S ⊆ Set.range J ∧ IsUnit (A.submatrix id J).det := by
  classical
  let T := hS.extend (Set.subset_univ _)
  have hST : S ⊆ T := hS.subset_extend _
  have hT : LinearIndepOn ℝ A.col T := hS.linearIndepOn_extend _
  have hspan : Submodule.span ℝ (Set.range fun i : T ↦ A.col i) =
      (⊤ : Submodule ℝ (Fin m → ℝ)) := by
    rw [← Set.image_eq_range]
    have hall : Submodule.span ℝ (Set.range A.col) = (⊤ : Submodule ℝ (Fin m → ℝ)) := by
      apply Submodule.eq_top_of_finrank_eq
      rw [← rank_eq_finrank_span_cols, hr, Module.finrank_fin_fun]
    apply top_unique
    rw [← hall, Submodule.span_le, ← Set.image_univ]
    exact hS.image_subset_span_image_extend (Set.subset_univ _)
  let e : Fin m ≃ T :=
    (Fintype.equivFinOfCardEq (by
      rw [← Module.finrank_eq_card_basis (Module.Basis.mk hT hspan.ge),
        Module.finrank_fin_fun])).symm
  let J := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨J, fun j hj ↦ ⟨e.symm ⟨j, hST hj⟩, ?_⟩, ?_⟩
  · change (e (e.symm ⟨j, hST hj⟩)).val = j
    simp
  · apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.linearIndependent_col_iff_isUnit.mp
    exact hT.comp e e.injective

/- Removing one index from the support of a minimal dependence leaves independent
columns. Extending them to a basis makes the ratios of circuit entries visible
as entries of the matrix in the definition of `chiBar`. -/

private abbrev support {n : ℕ} (v : Fin n → ℝ) : Set (Fin n) := {i | v i ≠ 0}

private def IsCircuit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) : Prop :=
  A *ᵥ v = 0 ∧ v ≠ 0 ∧
    ∀ w : Fin n → ℝ, w ≠ 0 → A *ᵥ w = 0 → support w ⊆ support v → support v ⊆ support w

private lemma circuit_smul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {v : Fin n → ℝ}
    (h : IsCircuit A v) {r : ℝ} (hr : r ≠ 0) : IsCircuit A (r • v) := by
  have he : support (r • v) = support v := by
    ext i
    simp [support, hr]
  refine ⟨by rw [mulVec_smul, h.1, smul_zero], smul_ne_zero hr h.2.1, ?_⟩
  rw [he]
  exact h.2.2

private lemma independent_cols_of_no_kernel {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : Set (Fin n)}
    (h : ∀ v : Fin n → ℝ, support v ⊆ S → A *ᵥ v = 0 → v = 0) :
    LinearIndepOn ℝ A.col S := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  let v (j : Fin n) : ℝ := if hj : j ∈ S then g ⟨j, hj⟩ else 0
  have hv : support v ⊆ S := fun j hj ↦ by
    by_contra hn
    exact hj (dite_eq_right hn)
  have hv0 : A *ᵥ v = 0 := by
    simp only [mulVec_eq_sum, IsCentralScalar.op_smul_eq_smul]
    change (∑ j, v j • A.col j) = 0
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j ↦ j ∈ S)]
    have hin (j : S) : v j = g j := dite_eq_left j.property
    have hout (j : {j // j ∉ S}) : v j = 0 := dite_eq_right j.property
    simp only [hin, hout, zero_smul, Finset.sum_const_zero, add_zero]
    exact hg
  have hzero := congrFun (h v hv hv0) i.val
  simpa [v, i.property] using hzero

private lemma circuit_entries_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hr : A.rank = m) {v : Fin n → ℝ} (hv : IsCircuit A v) {j : Fin n} (hj : v j ≠ 0)
    (i : Fin n) : |v i| ≤ max 1 (chiBar A) * |v j| := by
  classical
  by_cases hi : v i = 0
  · rw [hi, abs_zero]
    exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (abs_nonneg _)
  by_cases hij : i = j
  · subst i
    simpa using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (chiBar A)) (abs_nonneg (v j))
  let S := support v \ {j}
  obtain ⟨J, hJ, hdet⟩ := exists_columnBasis hr (S := S) (independent_cols_of_no_kernel
    fun w hw hk ↦ by
      by_contra hz
      have hm := hv.2.2 w hz hk (fun i hi ↦ (hw hi).1) hj
      exact (hw hm).2 rfl)
  obtain ⟨k, hk⟩ := hJ (show i ∈ S from ⟨hi, hij⟩)
  let G := A.submatrix id J
  let B := G⁻¹ * A
  have hB (k l : Fin m) : B k (J l) = (1 : Matrix (Fin m) (Fin m) ℝ) k l := by
    change (G⁻¹ * G) k l = _
    rw [nonsing_inv_mul _ hdet]
  have hkernel : B *ᵥ v = 0 := by
    rw [← mulVec_mulVec, hv.1, mulVec_zero]
  have hz (l : Fin n) (hl : l ≠ i) (hlj : l ≠ j) : B k l * v l = 0 := by
    by_cases hv' : v l = 0
    · simp [hv']
    obtain ⟨p, rfl⟩ := hJ (show l ∈ S from ⟨hv', hlj⟩)
    have hkp : k ≠ p := fun he ↦ hl (he ▸ hk)
    simp [hB, hkp]
  have he := congrFun hkernel k
  change (∑ l, B k l * v l) = 0 at he
  rw [← Finset.sum_subset (s₁ := {i, j}) (s₂ := Finset.univ)
    (Finset.subset_univ _) (fun l _ hl ↦ hz l (by aesop) (by aesop))] at he
  rw [Finset.sum_pair hij, ← hk, hB, one_apply_eq, one_mul, hk] at he
  have hb := entry_le_chiBar A J hdet k j
  have hv' : v i = -(B k j * v j) := by linarith only [he]
  rw [hv', abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb.trans (le_max_right _ _)) (abs_nonneg _)

private def Conformal {n : ℕ} (v w : Fin n → ℝ) : Prop :=
  ∀ i, ∃ r : ℝ, 0 ≤ r ∧ v i = r * w i

private lemma conformal_trans {n : ℕ} {u v w : Fin n → ℝ}
    (hu : Conformal u v) (hv : Conformal v w) : Conformal u w := by
  intro i
  obtain ⟨a, ha, he⟩ := hu i
  obtain ⟨b, hb, hf⟩ := hv i
  exact ⟨a * b, mul_nonneg ha hb, by rw [he, hf, mul_assoc]⟩

private lemma conformal_support {n : ℕ} {v w : Fin n → ℝ}
    (h : Conformal v w) : support v ⊆ support w := by
  intro i hi hw
  obtain ⟨r, _, hr⟩ := h i
  exact hi (by rw [hr, hw, mul_zero])

private lemma subtract_to_boundary {n : ℕ} {u v : Fin n → ℝ}
    (h : support v ⊆ support u) (hpos : ∃ i, 0 < v i / u i) :
    ∃ r : ℝ, 0 < r ∧ Conformal (u - r • v) u ∧ support (u - r • v) ⊂ support u := by
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j ↦ v j / u j)
    ⟨i, Finset.mem_univ _⟩
  let d := v j / u j
  have hd : 0 < d := hi.trans_le (hj _ (Finset.mem_univ _))
  have hju : u j ≠ 0 := by
    intro hz
    simp [d, hz] at hd
  have he (k : Fin n) : (u - d⁻¹ • v) k = (1 - (v k / u k) / d) * u k := by
    by_cases hk : u k = 0
    · have hv : v k = 0 := by
        by_contra hv
        exact h hv hk
      simp [hk, hv]
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hk, hd.ne']
  have hs : Conformal (u - d⁻¹ • v) u := fun k ↦ ⟨_,
    sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by simpa using hj k (Finset.mem_univ _))), he k⟩
  refine ⟨d⁻¹, inv_pos.mpr hd, hs, ⟨conformal_support hs, fun hsub ↦ hsub hju ?_⟩⟩
  rw [he]
  change (1 - d / d) * u j = 0
  simp [hd.ne']

private lemma exists_conformal_circuit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {u : Fin n → ℝ} (hu : A *ᵥ u = 0) (hu' : u ≠ 0) :
    ∃ v, IsCircuit A v ∧ Conformal v u := by
  classical
  let S (v : Fin n → ℝ) := Finset.univ.filter fun i ↦ v i ≠ 0
  have hstep : ∀ k, ∀ w : Fin n → ℝ, (S w).card ≤ k → A *ᵥ w = 0 → w ≠ 0 →
      ∃ v, IsCircuit A v ∧ Conformal v w := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro w hw hk hne
      by_cases hc : IsCircuit A w
      · exact ⟨w, hc, fun i ↦ ⟨1, zero_le_one, (one_mul (w i)).symm⟩⟩
      obtain ⟨v, hv, hkv, hsub, j, hj, hjv⟩ :
          ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = 0 ∧ support v ⊆ support w ∧
            ∃ j, w j ≠ 0 ∧ v j = 0 := by
        unfold IsCircuit at hc
        push Not at hc
        specialize hc hk hne
        obtain ⟨v, h1, h2, h3, h4⟩ := hc
        obtain ⟨j, hj, hj'⟩ := Set.not_subset.mp h4
        exact ⟨v, h1, h2, h3, j, hj, not_ne_iff.mp hj'⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      have hi' : v i ≠ 0 := hi
      let v' := (v i / w i) • v
      have hsub' : support v' ⊆ support w := by
        intro l hl
        apply hsub
        intro hz
        exact hl (by simp [v', hz])
      have hpos : 0 < v' i / w i := by
        simp only [v', Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← sq]
        exact sq_pos_of_ne_zero (div_ne_zero hi' (hsub hi'))
      obtain ⟨r, _, hconf, hss⟩ := subtract_to_boundary hsub' ⟨i, hpos⟩
      let z := w - r • v'
      have hs : S z ⊂ S w := by
        simpa only [S, ← Finset.coe_ssubset,
          Finset.coe_filter, Finset.coe_univ, Set.sep_univ, Finset.mem_univ, true_and] using hss
      obtain ⟨g, hg, hgw⟩ := ih _ ((Finset.card_lt_card hs).trans_le hw) z le_rfl
        (by simp [z, v', mulVec_sub, mulVec_smul, hk, hkv]) (by
          intro hz
          have he := congrFun hz j
          exact hj (by simpa [z, v', hjv] using he))
      exact ⟨g, hg, conformal_trans hgw hconf⟩
  exact hstep (S u).card u le_rfl hu hu'

private lemma conformal_circuit_decomposition {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {u : Fin n → ℝ} (hu : A *ᵥ u = 0) :
    ∃ G : Finset (Fin n → ℝ), G.card ≤ n ∧ (∑ g ∈ G, g) = u ∧
      ∀ g ∈ G, IsCircuit A g ∧ Conformal g u := by
  classical
  let S (v : Fin n → ℝ) := Finset.univ.filter fun i ↦ v i ≠ 0
  have hstep : ∀ k, ∀ w : Fin n → ℝ, (S w).card ≤ k → A *ᵥ w = 0 →
      ∃ G : Finset (Fin n → ℝ), G.card ≤ k ∧ (∑ g ∈ G, g) = w ∧
        ∀ g ∈ G, IsCircuit A g ∧ Conformal g w := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro w hw hk
      by_cases hzero : w = 0
      · exact ⟨∅, by simp [hzero]⟩
      obtain ⟨v, hv, hc⟩ := exists_conformal_circuit A hk hzero
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv.2.1
      have hi' : v i ≠ 0 := hi
      obtain ⟨a, ha, he⟩ := hc i
      have hwa : w i ≠ 0 := conformal_support hc hi'
      have hpos : 0 < v i / w i := by
        rw [he, mul_div_cancel_right₀ _ hwa]
        exact ha.lt_of_ne (fun hh ↦ hi' (by simp [he, ← hh]))
      obtain ⟨r, hr, hconf, hsub⟩ := subtract_to_boundary (conformal_support hc) ⟨i, hpos⟩
      let z := w - r • v
      have hs : S z ⊂ S w := by
        simpa only [S, ← Finset.coe_ssubset, Finset.coe_filter, Finset.coe_univ,
          Set.sep_univ, Finset.mem_univ, true_and] using hsub
      obtain ⟨G, hG, hsum, hGc⟩ := ih _ ((Finset.card_lt_card hs).trans_le hw) z le_rfl
        (by simp [z, mulVec_sub, mulVec_smul, hk, hv.1])
      have hnot : r • v ∉ G := by
        intro hmem
        obtain ⟨j, hj, hjz⟩ : ∃ j, w j ≠ 0 ∧ z j = 0 := by
          obtain ⟨j, hj, hjz⟩ := Set.exists_of_ssubset hsub
          exact ⟨j, hj, not_ne_iff.mp hjz⟩
        have hz : w j = (r • v) j := sub_eq_zero.mp hjz
        have hzero : (r • v) j = 0 := by
          by_contra hne
          exact conformal_support (hGc _ hmem).2 hne hjz
        exact hj (hz.trans hzero)
      refine ⟨insert (r • v) G, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnot]
        exact (Nat.succ_le_succ hG).trans (Finset.card_lt_card hs |>.trans_le hw)
      · rw [Finset.sum_insert hnot, hsum]
        exact add_sub_cancel _ _
      · intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · refine ⟨circuit_smul hv hr.ne', fun j ↦ ?_⟩
          obtain ⟨b, hb, he⟩ := hc j
          exact ⟨r * b, mul_nonneg hr.le hb, by simp [he, mul_assoc]⟩
        · exact ⟨(hGc g hg).1, conformal_trans (hGc g hg).2 hconf⟩
  obtain ⟨G, hG, he, hc⟩ := hstep _ u le_rfl hu
  refine ⟨G, hG.trans ?_, he, hc⟩
  simpa [S] using Finset.card_filter_le (s := Finset.univ) (fun i ↦ u i ≠ 0)

private lemma conformal_abs_le {n : ℕ} {G : Finset (Fin n → ℝ)} {w : Fin n → ℝ}
    (hs : ∑ g ∈ G, g = w) (hc : ∀ g ∈ G, Conformal g w)
    {g : Fin n → ℝ} (hg : g ∈ G) (i : Fin n) : |g i| ≤ |w i| := by
  have hsum : ∑ g ∈ G, g i = w i := by
    simpa only [Finset.sum_apply] using congrFun hs i
  have hpos (v) (hv : v ∈ G) (hi : 0 ≤ w i) : 0 ≤ v i := by
    obtain ⟨r, hr, he⟩ := hc v hv i
    rw [he]
    exact mul_nonneg hr hi
  have hneg (v) (hv : v ∈ G) (hi : w i ≤ 0) : v i ≤ 0 := by
    obtain ⟨r, hr, he⟩ := hc v hv i
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos hr hi
  rcases le_total 0 (w i) with hi | hi
  · rw [abs_of_nonneg hi, abs_of_nonneg (hpos _ hg hi), ← hsum]
    exact Finset.single_le_sum (fun v hv ↦ hpos v hv hi) hg
  · rw [abs_of_nonpos hi, abs_of_nonpos (hneg _ hg hi), ← hsum, ← Finset.sum_neg_distrib]
    exact Finset.single_le_sum (fun v hv ↦ neg_nonneg.mpr (hneg v hv hi)) hg

/- Truncating a vector to a set of coordinates need not preserve the kernel.
Instead, keep each conformal circuit whose smallest scale belongs to the set.
The gap between scales controls the error at every other coordinate. -/

private lemma truncate_kernel {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hr : A.rank = m) (X : Fin n → ℝ) (hX : ∀ i, 0 < X i)
    (L : Fin n → Prop) [DecidablePred L] {R M : ℝ} (hR : 1 < R) (hM : 0 ≤ M)
    (hgap : ∀ i j, (L i ↔ ¬L j) → X i ≤ X j / R ∨ X j ≤ X i / R)
    (w : Fin n → ℝ) (hw : A *ᵥ w = 0) (hwM : ∀ i, |w i| ≤ M * X i) :
    ∃ u : Fin n → ℝ, A *ᵥ u = 0 ∧
      ∀ i, |u i - (if L i then w i else 0)| ≤ (n : ℝ) * max 1 (chiBar A) * M / R * X i := by
  classical
  obtain ⟨G, hG, hsum, hc⟩ := conformal_circuit_decomposition A hw
  let select (g : Fin n → ℝ) : Prop :=
    ∃ j, L j ∧ g j ≠ 0 ∧ ∀ k, g k ≠ 0 → X j ≤ X k
  let u := ∑ g ∈ G.filter select, g
  refine ⟨u, ?_, fun i ↦ ?_⟩
  · change A.mulVecLin u = 0
    dsimp only [u]
    rw [map_sum]
    exact Finset.sum_eq_zero fun g hg ↦ (hc g (Finset.mem_filter.mp hg).1).1.1
  have hK : 0 ≤ max 1 (chiBar A) := zero_le_one.trans (le_max_left _ _)
  have hRp : 0 < R := zero_lt_one.trans hR
  have herr : 0 ≤ max 1 (chiBar A) * M / R * X i :=
    mul_nonneg (div_nonneg (mul_nonneg hK hM) hRp.le) (hX i).le
  have hbound (g) (hg : g ∈ G) (j) (hj : g j ≠ 0) (hmin : ∀ k, g k ≠ 0 → X j ≤ X k)
      (hopp : L j ↔ ¬L i) : |g i| ≤ max 1 (chiBar A) * M / R * X i := by
    by_cases hi : g i = 0
    · rw [hi, abs_zero]
      exact herr
    have hx : X j ≤ X i / R := by
      rcases hgap j i hopp with h | h
      · exact h
      · have he : X j / R < X j := (div_lt_iff₀ hRp).mpr (lt_mul_of_one_lt_right (hX j) hR)
        exact False.elim ((he.trans_le (hmin i hi)).not_ge h)
    calc
      _ ≤ max 1 (chiBar A) * |g j| := circuit_entries_le hr (hc g hg).1 hj i
      _ ≤ max 1 (chiBar A) * (M * X j) := mul_le_mul_of_nonneg_left
        ((conformal_abs_le hsum (fun v hv ↦ (hc v hv).2) hg j).trans (hwM j)) hK
      _ ≤ max 1 (chiBar A) * (M * (X i / R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hM) hK
      _ = _ := by ring
  have hsum' : ∑ g ∈ G, (if L i then g i else 0) = (if L i then w i else 0) := by
    split
    · simpa only [Finset.sum_apply] using congrFun hsum i
    · simp
  have hu' : u i = ∑ g ∈ G, (if select g then g i else 0) := by
    simp only [u, Finset.sum_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g _
    split <;> rfl
  rw [hu', ← hsum', ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _g ∈ G, max 1 (chiBar A) * M / R * X i := by
      apply Finset.sum_le_sum
      intro g hg
      by_cases hsel : select g <;> by_cases hi : L i
      · simpa [hsel, hi] using herr
      · simp only [ite_eq_left hsel, ite_eq_right hi, sub_zero]
        obtain ⟨j, hj, hj', hmin⟩ := hsel
        exact hbound g hg j hj' hmin (iff_of_true hj hi)
      · simp only [ite_eq_right hsel, ite_eq_left hi, zero_sub, abs_neg]
        let S := Finset.univ.filter fun k ↦ g k ≠ 0
        have hS : S.Nonempty := by
          obtain ⟨j, hj⟩ := Function.ne_iff.mp (hc g hg).1.2.1
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S X hS
        have hj' := (Finset.mem_filter.mp hj).2
        have hmin' (k) (hk : g k ≠ 0) : X j ≤ X k :=
          hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
        have hnj : ¬L j := fun hh ↦ hsel ⟨j, hh, hj', hmin'⟩
        exact hbound g hg j hj' hmin' (iff_of_false hnj (not_not.mpr hi))
      · simpa [hsel, hi] using herr
    _ = (G.card : ℝ) * (max 1 (chiBar A) * M / R * X i) := by simp
    _ ≤ _ := by
      calc
        _ ≤ (n : ℝ) * (max 1 (chiBar A) * M / R * X i) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG) herr
        _ = _ := by ring

private lemma centralPath_cross_bound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {t u : ℝ}
    {x x' s s' : Fin n → ℝ} {y y' : Fin m → ℝ}
    (h : IsCentralPathPoint A b c t x y s) (h' : IsCentralPathPoint A b c u x' y' s')
    (i : Fin n) : x' i * s i ≤ (n : ℝ) * (t + u) ∧ x i * s' i ≤ (n : ℝ) * (t + u) := by
  have hx (j) : 0 ≤ x' j * s j := mul_nonneg (h'.2.2.2.1 j).le (h.2.2.2.2 j).le
  have hs (j) : 0 ≤ x j * s' j := mul_nonneg (h.2.2.2.1 j).le (h'.2.2.2.2 j).le
  rw [← centralPath_crossGap h h']
  exact ⟨(Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hs j)),
    (Finset.single_le_sum (fun j _ ↦ hs j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ hx j))⟩

private lemma centralPath_ratio_bound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {t u : ℝ}
    {x x' s s' : Fin n → ℝ} {y y' : Fin m → ℝ}
    (h : IsCentralPathPoint A b c t x y s) (h' : IsCentralPathPoint A b c u x' y' s')
    (hu : u ≤ t) (i : Fin n) :
    x' i / x i ≤ 2 * n ∧ s' i / s i ≤ 2 * n := by
  have H := centralPath_cross_bound h h' i
  have hh := mul_le_mul_of_nonneg_left (add_le_add_left hu t) (Nat.cast_nonneg n)
  refine ⟨(div_le_iff₀ (h.2.2.2.1 i)).mpr ?_, (div_le_iff₀ (h.2.2.2.2 i)).mpr ?_⟩
  · apply le_of_mul_le_mul_right _ (h.2.2.2.2 i)
    rw [mul_assoc, h.1 i]
    exact H.1.trans (by linarith only [hh])
  · apply le_of_mul_le_mul_right _ (h.2.2.2.1 i)
    rw [mul_assoc, mul_comm (s i), h.1 i, mul_comm (s' i)]
    exact H.2.trans (by linarith only [hh])

private lemma normalize_distance {w v X E : ℝ} (hX : 0 < X)
    (h : |w - v| ≤ E * X) : |w / X - v / X| ≤ E := by
  rwa [← sub_div, abs_div, abs_of_pos hX, div_le_iff₀ hX]

private lemma curvature_pow_four_le_of_separation
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hr : A.rank = m)
    {b : Fin m → ℝ} {c : Fin n → ℝ} {x s : ℝ → Fin n → ℝ} {y : ℝ → Fin m → ℝ}
    (h : ∀ t, 0 < t → IsCentralPathPoint A b c t (x t) (y t) (s t))
    {t u R δ : ℝ} (hu : 0 < u) (hut : u ≤ t) (hR : 1 < R) (hδ : 0 ≤ δ)
    (L : Fin n → Prop)
    (hgap : ∀ i j, (L i ↔ ¬L j) → x t i ≤ x t j / R ∨ x t j ≤ x t i / R)
    (hL : ∀ i, L i → x u i / x t i ≤ δ) (hS : ∀ i, ¬L i → s u i / s t i ≤ δ) :
    curvature x s t ^ 4 ≤
      2 * (n : ℝ) ^ 3 * (δ + (n : ℝ) * max 1 (chiBar A) * (1 + 2 * n) / R) := by
  classical
  have ht := hu.trans_le hut
  have hX := (h t ht).2.2.2.1
  have hY := (h t ht).2.2.2.2
  let M := 1 + 2 * (n : ℝ)
  let D := (n : ℝ) * max 1 (chiBar A) / R
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hD : 0 ≤ D := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (le_max_left _ _))) (by linarith)
  have hrhs : 0 ≤ 2 * (n : ℝ) ^ 3 * (δ + D * M) :=
    mul_nonneg (by positivity) (add_nonneg hδ (mul_nonneg hD hM))
  have hrhs' : 0 ≤ 2 * (n : ℝ) ^ 3 * (δ + (n : ℝ) * max 1 (chiBar A) * M / R) := by
    simpa only [D, div_mul_eq_mul_div] using hrhs
  by_cases hx : DifferentiableAt ℝ x t
  swap
  · simpa [curvature, deriv_zero_of_not_differentiableAt hx] using hrhs'
  by_cases hs : DifferentiableAt ℝ s t
  swap
  · simpa [curvature, deriv_zero_of_not_differentiableAt hs] using hrhs'
  obtain ⟨hp, hq, hd⟩ := path_deriv_identities h ht hx hs
  let a (i : Fin n) := s t i * deriv x t i
  let z (i : Fin n) := x t i * deriv s t i
  obtain ⟨ho, he⟩ := normalized_deriv_energy (h t ht).1 (hq _ hp) hd
  have ha2 (i : Fin n) : a i ^ 2 ≤ n := by
    change (∑ i, a i ^ 2) + (∑ i, z i ^ 2) = n at he
    exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans he.le)
  have hz2 (i : Fin n) : z i ^ 2 ≤ n := by
    change (∑ i, a i ^ 2) + (∑ i, z i ^ 2) = n at he
    exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans he.le)
  have hAbs {v : ℝ} (i : Fin n) (hv : v ^ 2 ≤ n) : |v| ≤ n := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (i.val.zero_le.trans_lt i.isLt)
    apply abs_le_of_sq_le_sq ?_ (by positivity)
    exact hv.trans (by nlinarith only [hn])
  have hdX (i : Fin n) : |x t i - x u i| ≤ M * x t i := by
    have hh := (div_le_iff₀ (hX i)).mp (centralPath_ratio_bound (h t ht) (h u hu) hut i).1
    exact (abs_sub _ _).trans (by
      rw [abs_of_pos (hX i), abs_of_pos ((h u hu).2.2.2.1 i)]
      dsimp [M]
      nlinarith only [hh])
  have hdY (i : Fin n) : |(s t i - s u i) / s t i| ≤ M := by
    have hh := (centralPath_ratio_bound (h t ht) (h u hu) hut i).2
    rw [sub_div, div_self (hY i).ne']
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_of_nonneg (div_nonneg ((h u hu).2.2.2.2 i).le (hY i).le)]
    exact add_le_add_right hh 1
  obtain ⟨v, hv, hvE⟩ := truncate_kernel hr (x t) hX L hR hM hgap (x t - x u)
    (by rw [mulVec_sub, (h t ht).2.1, (h u hu).2.1, sub_self]) hdX
  have haX (i : Fin n) : t * deriv x t i = a i * x t i := by
    calc
      _ = (x t i * s t i) * deriv x t i := by rw [(h t ht).1 i]
      _ = _ := by dsimp [a]; ring
  obtain ⟨w, hw, hwE⟩ := truncate_kernel hr (x t) hX (fun i ↦ ¬L i) hR
    (Nat.cast_nonneg n) (fun i j hij ↦ (hgap j i (by simpa using hij.symm)).symm)
    (t • deriv x t) (by rw [mulVec_smul, hp, smul_zero]) (fun i ↦ by
      change |t * deriv x t i| ≤ (n : ℝ) * x t i
      rw [haX, abs_mul, abs_of_pos (hX i)]
      exact mul_le_mul_of_nonneg_right (hAbs i (ha2 i)) (hX i).le)
  let F (i : Fin n) := v i / x t i
  let G (i : Fin n) := w i / x t i
  let B (i : Fin n) := (s t i - s u i) / s t i
  have hv' (i : Fin n) : |(if L i then 1 else 0) - F i| ≤ δ + D * M := by
    let J := (if L i then (x t - x u) i else 0) / x t i
    have hJ : |(if L i then 1 else 0) - J| ≤ δ := by
      by_cases hi : L i
      · simp only [J, ite_eq_left hi, Pi.sub_apply, sub_div, div_self (hX i).ne', sub_sub_cancel]
        rw [abs_of_nonneg (div_nonneg ((h u hu).2.2.2.1 i).le (hX i).le)]
        exact hL i hi
      · simpa [J, hi] using hδ
    have hvd : |J - F i| ≤ (n : ℝ) * max 1 (chiBar A) * M / R := by
      rw [abs_sub_comm]
      exact normalize_distance (hX i) (hvE i)
    have hh := (abs_sub_le (if L i then (1 : ℝ) else 0) J (F i)).trans (add_le_add hJ hvd)
    exact hh.trans_eq (by dsimp [D]; ring)
  have hw' (i : Fin n) : |G i - (if L i then 0 else a i)| ≤ D * n := by
    have heq : (if ¬L i then (t • deriv x t) i else 0) / x t i =
        (if L i then 0 else a i) := by
      by_cases hi : L i
      · simp [hi]
      · simp [hi, haX, (hX i).ne']
    rw [← heq]
    exact (normalize_distance (hX i) (hwE i)).trans_eq (by dsimp [D]; ring)
  have hB (i : Fin n) : |(if L i then 0 else a i) - G i * B i| ≤
      (n : ℝ) * (δ + D * M) := by
    let a₀ : ℝ := if L i then 0 else a i
    change |a₀ - G i * B i| ≤ _
    have heq : a₀ - G i * B i = a₀ * (1 - B i) + (a₀ - G i) * B i := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    have hfirst : |a₀ * (1 - B i)| ≤ (n : ℝ) * δ := by
      by_cases hi : L i
      · simpa [a₀, hi] using mul_nonneg (Nat.cast_nonneg n) hδ
      · have hB' : 1 - B i = s u i / s t i := by
          simp [B, sub_div, (hY i).ne']
        rw [hB', abs_mul, abs_of_nonneg (div_nonneg ((h u hu).2.2.2.2 i).le (hY i).le)]
        exact mul_le_mul (by simpa [a₀, hi] using hAbs i (ha2 i)) (hS i hi)
          (div_nonneg ((h u hu).2.2.2.2 i).le (hY i).le) (Nat.cast_nonneg n)
    have hsecond : |(a₀ - G i) * B i| ≤ (D * n) * M := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (hw' i) (hdY i) (abs_nonneg _) (by positivity)
    exact (add_le_add hfirst hsecond).trans_eq (by ring)
  have hqv : ∑ i, z i * F i = 0 := by
    convert hq v hv using 1
    simp only [dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [F, z]
    field_simp [(hX i).ne']
  have hws : ∑ i, G i * B i = 0 := by
    have hs' : s t - s u = Aᵀ *ᵥ (y u - y t) := by
      rw [mulVec_sub, eq_sub_of_add_eq (h t ht).2.2.1, eq_sub_of_add_eq (h u hu).2.2.1]
      abel
    have hdot : w ⬝ᵥ (s t - s u) = 0 := by
      rw [hs', dotProduct_transpose_mulVec, hw, dotProduct_zero]
    have heq (i) : G i * B i = w i * (s t i - s u i) / t := by
      dsimp [G, B]
      rw [div_mul_div_comm, (h t ht).1]
    simp only [heq, ← Finset.sum_div]
    change (w ⬝ᵥ (s t - s u)) / t = 0
    rw [hdot, zero_div]
  have ho' : ∑ i, a i * z i = 0 := ho
  let E (i : Fin n) := if L i then z i ^ 2 else a i ^ 2
  have hE : ∑ i, E i ≤ 2 * (n : ℝ) ^ 2 * (δ + D * M) := by
    have heq (i) : E i + a i * z i =
        (if L i then 0 else a i) + z i * (if L i then 1 else 0) := by
      have hdi : a i + z i = 1 := hd i
      by_cases hi : L i <;> simp [E, hi] <;>
        nlinarith only [congrArg (fun v ↦ v * a i) hdi, congrArg (fun v ↦ v * z i) hdi]
    have heq' : ∑ i, E i = ∑ i, ((if L i then 0 else a i) - G i * B i +
        z i * ((if L i then 1 else 0) - F i)) := by
      simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hws, sub_zero, hqv]
      have hsum := congrArg (fun f : Fin n → ℝ ↦ ∑ i, f i) (funext heq)
      simpa only [Finset.sum_add_distrib, ho', add_zero] using hsum
    rw [heq']
    calc
      _ ≤ ∑ _i : Fin n, ((n : ℝ) * (δ + D * M) + (n : ℝ) * (δ + D * M)) := by
        apply Finset.sum_le_sum
        intro i _
        apply add_le_add ((le_abs_self _).trans (hB i))
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact mul_le_mul (hAbs i (hz2 i)) (hv' i) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by simp; ring
  have hprod (i) : (t * deriv x t i * deriv s t i) ^ 2 = a i ^ 2 * z i ^ 2 := by
    calc
      _ = ((x t i * s t i) * deriv x t i * deriv s t i) ^ 2 := by rw [(h t ht).1 i]
      _ = _ := by dsimp [a, z]; ring
  rw [curvature_pow_four]
  simp only [hprod]
  calc
    _ ≤ ∑ i, (n : ℝ) * E i := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : L i
      · simpa [E, hi] using mul_le_mul_of_nonneg_right (ha2 i) (sq_nonneg (z i))
      · simpa [E, hi, mul_comm] using mul_le_mul_of_nonneg_right (hz2 i) (sq_nonneg (a i))
    _ ≤ (n : ℝ) * (2 * (n : ℝ) ^ 2 * (δ + D * M)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
    _ = _ := by dsimp [D, M]; ring

/- At a reference point with primal and slack coordinates `a` and `b`, a circuit
provides a candidate value for coordinate `i`. Its positive entries give a linear
term `t / b k` and its negative entries, if present, impose a constant cap `a j`.
The profile is the largest of these values and the initial value `a i`. -/

private abbrev CapacityIndex (n : ℕ) := Option (Option (Fin n) × Fin n)

private noncomputable def capacity {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    CapacityIndex n → ℝ
  | none => a i
  | some (none, k) => t / b k
  | some (some j, k) => min (a j) (t / b k)

private def IsCapacityIndex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (a b : Fin n → ℝ) (i : Fin n) : CapacityIndex n → Prop
  | none => True
  | some (j, k) => ∃ g, IsCircuit A g ∧ 0 < g i ∧ 0 < g k ∧
      (∀ l, 0 < g l → b l ≤ b k) ∧
      match j with
      | none => ∀ l, 0 ≤ g l
      | some j => g j < 0 ∧ ∀ l, g l < 0 → a j ≤ a l

private lemma circuit_capacity_index {n : ℕ}
    (a b g : Fin n → ℝ) (i : Fin n) (hg : 0 < g i) :
    ∃ j : Option (Fin n), ∃ k : Fin n, 0 < g k ∧ (∀ l, 0 < g l → b l ≤ b k) ∧
      match j with
      | none => ∀ l, 0 ≤ g l
      | some j => g j < 0 ∧ ∀ l, g l < 0 → a j ≤ a l := by
  let P := Finset.univ.filter fun i ↦ 0 < g i
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image P b
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
  have hp := (Finset.mem_filter.mp hk).2
  have hmax' (l) (hl : 0 < g l) : b l ≤ b k :=
    hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
  by_cases hnonneg : ∀ l, 0 ≤ g l
  · exact ⟨none, k, hp, hmax', hnonneg⟩
  · push Not at hnonneg
    let N := Finset.univ.filter fun i ↦ g i < 0
    obtain ⟨l, hl⟩ := hnonneg
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image N a
      ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
    exact ⟨some j, k, hp, hmax', (Finset.mem_filter.mp hj).2,
      fun l hl ↦ hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)⟩

private noncomputable def profile {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (a b : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  sSup (capacity a b i t '' {q | IsCapacityIndex A a b i q})

private lemma capacity_le_profile {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (a b : Fin n → ℝ) (i : Fin n) (t : ℝ) (q : CapacityIndex n)
    (hq : IsCapacityIndex A a b i q) : capacity a b i t q ≤ profile A a b i t := by
  apply le_csSup ((Set.finite_range (capacity a b i t)).bddAbove.mono (Set.image_subset_range _ _))
  exact ⟨q, hq, rfl⟩

private lemma profile_attained {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (a b : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ∃ q, IsCapacityIndex A a b i q ∧ capacity a b i t q = profile A a b i t := by
  let S := capacity a b i t '' {q | IsCapacityIndex A a b i q}
  have hfin : S.Finite := (Set.finite_range (capacity a b i t)).subset (Set.image_subset_range _ _)
  have hne : S.Nonempty := ⟨_, none, trivial, rfl⟩
  exact hne.csSup_mem hfin

private lemma path_profile_compare {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hr : A.rank = m)
    {b : Fin m → ℝ} {c : Fin n → ℝ} {t t₀ : ℝ} (ht₀ : 0 < t₀) (h₀t : t₀ ≤ t)
    {x a s d : Fin n → ℝ} {y y₀ : Fin m → ℝ}
    (hc : IsCentralPathPoint A b c t x y s) (hc₀ : IsCentralPathPoint A b c t₀ a y₀ d)
    (i : Fin n) :
    profile A a d i t ≤ 3 * (n : ℝ) ^ 2 * max 1 (chiBar A) * x i ∧
    x i ≤ 3 * (n : ℝ) ^ 2 * max 1 (chiBar A) * profile A a d i t := by
  classical
  let K := max 1 (chiBar A)
  let P := profile A a d i t
  have hK : 1 ≤ K := le_max_left _ _
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt (i.val.zero_le.trans_lt i.isLt))
  have ht := ht₀.trans_le h₀t
  have hx := hc.2.2.2.1
  have hs := hc.2.2.2.2
  have ha := hc₀.2.2.2.1
  have hd := hc₀.2.2.2.2
  have hbase : a i ≤ P := capacity_le_profile A a d i t none trivial
  have hP : 0 < P := (ha i).trans_le hbase
  have hcross (j) : x j * d j ≤ 2 * (n : ℝ) * t := by
    have hle := mul_le_mul_of_nonneg_left (add_le_add_left h₀t t) (Nat.cast_nonneg n)
    exact (centralPath_cross_bound hc hc₀ j).2.trans (by linarith only [hle])
  refine ⟨?_, ?_⟩
  · obtain ⟨q, hq, hval⟩ := profile_attained A a d i t
    cases q with
    | none =>
      have hl := (div_le_iff₀ (hx i)).mp (centralPath_ratio_bound hc hc₀ h₀t i).1
      change a i = P at hval
      change P ≤ 3 * (n : ℝ) ^ 2 * K * x i
      rw [← hval]
      refine hl.trans (mul_le_mul_of_nonneg_right ?_ (hx i).le)
      nlinarith only [hn, hK, mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hn),
        mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg (n : ℝ))]
    | some q =>
      obtain ⟨j, k⟩ := q
      change capacity a d i t (some (j, k)) = P at hval
      obtain ⟨g, hg, hgi, _, hmax, hmin⟩ := hq
      have hval' (l) (hl : g l < 0) : P ≤ a l := by
        cases j with
        | none => exact False.elim (hl.not_ge (hmin l))
        | some j =>
          rw [← hval, capacity]
          exact (min_le_left _ _).trans (hmin.2 l hl)
      have hval'' (l) (hl : 0 < g l) : P ≤ t / d l := by
        rw [← hval]
        have hle := div_le_div_of_nonneg_left ht.le (hd l) (hmax l hl)
        cases j with
        | none => exact hle
        | some j => exact (min_le_right _ _).trans hle
      let v := a + (P / (K * g i)) • g
      have hstepPos : 0 < P / (K * g i) := div_pos hP (mul_pos hKp hgi)
      have hstep (l) : |P / (K * g i) * g l| ≤ P := by
        rw [abs_mul, abs_of_pos hstepPos]
        calc
          _ ≤ (P / (K * g i)) * (K * g i) := by
            apply mul_le_mul_of_nonneg_left _ hstepPos.le
            simpa only [abs_of_pos hgi] using circuit_entries_le hr hg hgi.ne' l
          _ = P := div_mul_cancel₀ _ (mul_pos hKp hgi).ne'
      have hv (l) : 0 ≤ v l := by
        change 0 ≤ a l + P / (K * g i) * g l
        by_cases hl : 0 ≤ g l
        · exact add_nonneg (ha l).le (mul_nonneg hstepPos.le hl)
        · have hl' := hval' l (lt_of_not_ge hl)
          linarith only [hl', neg_le_abs (P / (K * g i) * g l), hstep l]
      have hvd (l) : v l * d l ≤ t₀ + t := by
        change (a l + P / (K * g i) * g l) * d l ≤ _
        rw [add_mul, hc₀.1 l]
        apply add_le_add_right
        by_cases hl : 0 < g l
        · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hstep l)) (hd l).le |>.trans
            ((le_div_iff₀ (hd l)).mp (hval'' l hl))
        · exact (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hstepPos.le (le_of_not_gt hl)) (hd l).le).trans ht.le
      have hvb : A *ᵥ v = b := by simp [v, mulVec_add, mulVec_smul, hc₀.2.1, hg.1]
      have hvdot : v ⬝ᵥ s ≤ 3 * (n : ℝ) * t := by
        have hv0 : (v - x) ⬝ᵥ (s - d) = 0 := by
          have hsd : s - d = Aᵀ *ᵥ (y₀ - y) := by
            rw [mulVec_sub, eq_sub_of_add_eq hc.2.2.1, eq_sub_of_add_eq hc₀.2.2.1]
            abel
          rw [hsd, dotProduct_transpose_mulVec, mulVec_sub, hvb, hc.2.1, sub_self, dotProduct_zero]
        have hxsd : x ⬝ᵥ s = (n : ℝ) * t := by simp [dotProduct, hc.1]
        have hxd : 0 ≤ x ⬝ᵥ d :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx j).le (hd j).le
        have hvd' : v ⬝ᵥ d ≤ (n : ℝ) * (t₀ + t) := by
          simpa only [dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hvd j)
        simp only [sub_dotProduct, dotProduct_sub] at hv0
        nlinarith only [hv0, hxsd, hxd, hvd', mul_le_mul_of_nonneg_left h₀t (Nat.cast_nonneg n)]
      have hvi : v i ≤ 3 * (n : ℝ) * x i := by
        apply le_of_mul_le_mul_right _ (hs i)
        rw [mul_assoc, hc.1 i]
        exact (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hv j) (hs j).le)
          (Finset.mem_univ i)).trans hvdot
      have hlow : P / K ≤ v i := by
        change P / K ≤ a i + P / (K * g i) * g i
        rw [← div_div, div_mul_cancel₀ _ hgi.ne']
        linarith only [ha i]
      apply (div_le_iff₀ hKp).mp at hlow
      calc
        P ≤ (3 * (n : ℝ) * x i) * K := hlow.trans (mul_le_mul_of_nonneg_right hvi hKp.le)
        _ ≤ _ := by
          have hh : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn]
          calc
            _ = 3 * (n : ℝ) * (K * x i) := by ring
            _ ≤ 3 * (n : ℝ) ^ 2 * (K * x i) :=
              mul_le_mul_of_nonneg_right (by linarith only [hh]) (mul_nonneg hKp.le (hx i).le)
            _ = _ := by ring
  · obtain ⟨G, hG, hsum, hGc⟩ := conformal_circuit_decomposition A
      (u := x - a) (by rw [mulVec_sub, hc.2.1, hc₀.2.1, sub_self])
    have hbound (g) (hg : g ∈ G) : g i ≤ 2 * (n : ℝ) * K * P := by
      by_cases hgi : 0 < g i
      swap
      · exact (le_of_not_gt hgi).trans (by positivity)
      obtain ⟨j, k, hgk, hmax, hmin⟩ := circuit_capacity_index a d g i hgi
      have hq : IsCapacityIndex A a d i (some (j, k)) :=
        ⟨g, (hGc g hg).1, hgi, hgk, hmax, hmin⟩
      have hPos (l) (hl : 0 < g l) : g l ≤ x l := by
        obtain ⟨r, hr, he⟩ := (hGc g hg).2 l
        have hh := pos_of_mul_pos_right (he ▸ hl) hr
        have hle := conformal_abs_le hsum (fun g hg ↦ (hGc g hg).2) hg l
        rw [abs_of_pos hl, abs_of_pos hh] at hle
        exact hle.trans (by simpa using sub_le_self (x l) (ha l).le)
      have hNeg (l) (hl : g l < 0) : |g l| ≤ a l := by
        obtain ⟨r, hr, he⟩ := (hGc g hg).2 l
        have hh := neg_of_mul_neg_right (he ▸ hl) hr
        have hle := conformal_abs_le hsum (fun g hg ↦ (hGc g hg).2) hg l
        rw [abs_of_neg hh] at hle
        exact hle.trans (by simpa using sub_le_self (a l) (hx l).le)
      have hcost : g i ≤ 2 * (n : ℝ) * K * (t / d k) := by
        have hx' : x k ≤ 2 * (n : ℝ) * (t / d k) := by
          rw [← mul_div_assoc]
          exact (le_div_iff₀ (hd k)).mpr (hcross k)
        calc
          _ ≤ K * g k := by
            simpa only [abs_of_pos hgi, abs_of_pos hgk] using
              circuit_entries_le hr (hGc g hg).1 hgk.ne' i
          _ ≤ K * (2 * (n : ℝ) * (t / d k)) :=
            mul_le_mul_of_nonneg_left ((hPos k hgk).trans hx') hKp.le
          _ = _ := by ring
      have hcap : g i ≤ 2 * (n : ℝ) * K * capacity a d i t (some (j, k)) := by
        cases j with
        | none => exact hcost
        | some j =>
          have h1 : g i ≤ K * a j := by
            have hh := circuit_entries_le hr (hGc g hg).1 hmin.1.ne i
            rw [abs_of_pos hgi] at hh
            exact hh.trans (mul_le_mul_of_nonneg_left (hNeg j hmin.1) hKp.le)
          have h2 : K * a j ≤ 2 * (n : ℝ) * K * a j := by
            have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * (n : ℝ) by linarith)
              (mul_nonneg hKp.le (ha j).le)
            nlinarith only [hh]
          change g i ≤ 2 * (n : ℝ) * K * min (a j) (t / d k)
          rcases le_total (a j) (t / d k) with hle | hle
          · rw [min_eq_left hle]
            exact h1.trans h2
          · rw [min_eq_right hle]
            exact hcost
      exact hcap.trans (mul_le_mul_of_nonneg_left (capacity_le_profile A a d i t _ hq)
        (by positivity))
    have hh : x i - a i ≤ (n : ℝ) * (2 * (n : ℝ) * K * P) := by
      have hsum' : ∑ g ∈ G, g i = x i - a i := by
        simpa only [Finset.sum_apply, Pi.sub_apply] using congrFun hsum i
      rw [← hsum']
      calc
        _ ≤ ∑ _g ∈ G, 2 * (n : ℝ) * K * P := Finset.sum_le_sum hbound
        _ ≤ _ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG) (by positivity)
    change x i ≤ 3 * (n : ℝ) ^ 2 * K * P
    have hh' : P ≤ (n : ℝ) ^ 2 * K * P := by
      have hnk : 1 ≤ (n : ℝ) ^ 2 * K := one_le_mul_of_one_le_of_one_le (by nlinarith only [hn]) hK
      simpa using mul_le_mul_of_nonneg_right hnk hP.le
    nlinarith only [hh, hh', hbase]

private noncomputable def evaluateProfile {n : ℕ} (a d : Fin n → ℝ) (t : ℝ) :
    Fin n ⊕ Fin n → ℝ
  | .inl i => a i
  | .inr j => t / d j

-- Between successive crossings a profile follows one constant or one linear term.
private lemma profile_shape {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {a d : Fin n → ℝ} {t R : ℝ}
    (hle : ∀ j k, a j < t / d k ∧ a j ≤ (t / R) / d k ∨ t / d k < a j)
    (hR : 1 < R) (hd : ∀ k, 0 < d k) (ht : 0 < t) (i : Fin n) :
    ∃ p, profile A a d i t = evaluateProfile a d t p ∧
      profile A a d i (t / R) = evaluateProfile a d (t / R) p := by
  have hdiv (k : Fin n) : (t / R) / d k = (t / d k) / R := by ring
  have hmono (k : Fin n) : (t / R) / d k ≤ t / d k := by
    rw [hdiv]
    exact div_le_self (div_nonneg ht.le (hd k).le) hR.le
  have havail (q : CapacityIndex n) :
      ∃ p, capacity a d i t q = evaluateProfile a d t p ∧
        capacity a d i (t / R) q = evaluateProfile a d (t / R) p := by
    rcases q with _ | ⟨j, k⟩
    · exact ⟨.inl i, rfl, rfl⟩
    rcases j with _ | j
    · exact ⟨.inr k, rfl, rfl⟩
    rcases hle j k with ⟨h, h'⟩ | h
    · exact ⟨.inl j, min_eq_left h.le, min_eq_left h'⟩
    · exact ⟨.inr k, min_eq_right h.le, min_eq_right ((hmono k).trans h.le)⟩
  have horder (p q : Fin n ⊕ Fin n) :
      evaluateProfile a d t p ≤ evaluateProfile a d t q →
        evaluateProfile a d (t / R) p ≤ evaluateProfile a d (t / R) q := by
    rcases p with j | j <;> rcases q with k | k
    · exact id
    · intro h
      exact (hle j k).resolve_right (not_lt_of_ge h) |>.2
    · intro h
      exact (hmono j).trans h
    · intro h
      change (t / R) / d j ≤ (t / R) / d k
      rw [hdiv, hdiv]
      exact div_le_div_of_nonneg_right h (by linarith)
  obtain ⟨q, hq, heq⟩ := profile_attained A a d i t
  obtain ⟨p, hp, hp'⟩ := havail q
  refine ⟨p, heq.symm.trans hp, le_antisymm ?_ ?_⟩
  · obtain ⟨q', hq', heq'⟩ := profile_attained A a d i (t / R)
    obtain ⟨p', hpp, hpp'⟩ := havail q'
    rw [← heq', hpp']
    apply horder
    rw [← hpp, ← hp, heq]
    exact capacity_le_profile A a d i t q' hq'
  · rw [← hp']
    exact capacity_le_profile A a d i (t / R) q hq

private lemma path_separation_of_thresholds {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hr : A.rank = m) {b : Fin m → ℝ} {c : Fin n → ℝ}
    {x s : ℝ → Fin n → ℝ} {y : ℝ → Fin m → ℝ}
    (h : ∀ t, 0 < t → IsCentralPathPoint A b c t (x t) (y t) (s t))
    {t₀ t R : ℝ} (ht₀ : 0 < t₀) (h₀t : t₀ ≤ t / R) (ht : 0 < t) (hR : 1 < R)
    (P : ℝ) (hP : 1 ≤ P) (hPA : P = 3 * (n : ℝ) ^ 2 * max 1 (chiBar A))
    (hsep : ∀ j k, x t₀ j ≤ (t / s t₀ k) / (P ^ 2 * R) ∨
      t / s t₀ k ≤ x t₀ j / (P ^ 2 * R)) :
    ∃ L : Fin n → Prop,
      (∀ i j, (L i ↔ ¬L j) → x t i ≤ x t j / R ∨ x t j ≤ x t i / R) ∧
      (∀ i, L i → x (t / R) i / x t i ≤ P ^ 2 / R) ∧
      ∀ i, ¬L i → s (t / R) i / s t i ≤ P ^ 2 / R := by
  classical
  let a := x t₀
  let d := s t₀
  let u := t / R
  have hRp : 0 < R := by linarith
  have hPp : 0 < P := by linarith
  have hPr : 1 < P ^ 2 * R := by
    nlinarith only [hP, hR, mul_nonneg (show 0 ≤ P ^ 2 - 1 by nlinarith only [hP]) hRp.le]
  have hu : 0 < u := ht₀.trans_le h₀t
  have hut : u ≤ t := div_le_self ht.le hR.le
  have ha := (h t₀ ht₀).2.2.2.1
  have hd := (h t₀ ht₀).2.2.2.2
  have hle (j k : Fin n) : a j < t / d k ∧ a j ≤ (t / R) / d k ∨ t / d k < a j := by
    rcases hsep j k with hleft | hright
    · left
      refine ⟨hleft.trans_lt (div_lt_self (div_pos ht (hd k)) hPr), hleft.trans ?_⟩
      rw [← div_div]
      have he : (t / R) / d k = t / d k / R := by ring
      rw [he]
      exact div_le_div_of_nonneg_right (div_le_self (div_nonneg ht.le (hd k).le)
        (by nlinarith only [hP])) hRp.le
    · exact Or.inr (hright.trans_lt (div_lt_self (ha j) hPr))
  choose p hp hup using profile_shape A hle hR hd ht
  let L (i : Fin n) := ∃ k, p i = Sum.inr k
  have hcompare (i : Fin n) :
      evaluateProfile a d t (p i) ≤ P * x t i ∧
      x t i ≤ P * evaluateProfile a d t (p i) := by
    rw [← hp, hPA]
    exact path_profile_compare hr ht₀ (h₀t.trans hut) (h t ht) (h t₀ ht₀) i
  have hcompare' (i : Fin n) :
      evaluateProfile a d u (p i) ≤ P * x u i ∧
      x u i ≤ P * evaluateProfile a d u (p i) := by
    rw [← hup, hPA]
    exact path_profile_compare hr ht₀ h₀t (h u hu) (h t₀ ht₀) i
  have hsOnly (i : Fin n) (hi : ¬L i) : ∃ j, p i = Sum.inl j := by
    cases hpi : p i with
    | inl j => exact ⟨j, rfl⟩
    | inr k => exact (hi ⟨k, hpi⟩).elim
  have hgap (i j : Fin n) (hi : L i) (hj : ¬L j) :
      x t i ≤ x t j / R ∨ x t j ≤ x t i / R := by
    obtain ⟨k, hk⟩ := hi
    obtain ⟨l, hl⟩ := hsOnly j hj
    have hcI := hcompare i
    have hcJ := hcompare j
    rw [hk] at hcI
    rw [hl] at hcJ
    dsimp [evaluateProfile] at hcI hcJ
    have transfer {X Y X' Y' : ℝ} (hsmall : X ≤ Y / (P ^ 2 * R))
        (hX : X' ≤ P * X) (hY : Y ≤ P * Y') : X' ≤ Y' / R := by
      apply (le_div_iff₀ hRp).mpr
      have hmul := (le_div_iff₀ (mul_pos (sq_pos_of_ne_zero hPp.ne') hRp)).mp hsmall
      have hl := mul_le_mul_of_nonneg_right hX hRp.le
      have hh : P * P * (X' * R) ≤ P * P * Y' := by
        nlinarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg hPp.le hPp.le),
          mul_le_mul_of_nonneg_left hmul hPp.le,
          mul_le_mul_of_nonneg_left hY hPp.le]
      exact le_of_mul_le_mul_left hh (mul_pos hPp hPp)
    rcases hsep l k with hh | hh
    · exact Or.inr (transfer hh hcJ.2 hcI.1)
    · exact Or.inl (transfer hh hcI.2 hcJ.1)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : L i
    · exact hgap i j hi (hij.mp hi)
    · exact (hgap j i (not_not.mp (mt hij.mpr hi)) hi).symm
  · rintro i ⟨k, hk⟩
    have htI := (hcompare i).1
    have huI := (hcompare' i).2
    simp only [hk, evaluateProfile] at htI huI
    have he : u / d k = (t / d k) / R := by dsimp [u]; ring
    rw [he] at huI
    apply (div_le_iff₀ ((h t ht).2.2.2.1 i)).mpr
    refine huI.trans ?_
    calc
      _ ≤ P * ((P * x t i) / R) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htI hRp.le) hPp.le
      _ = _ := by ring
  · intro i hi
    obtain ⟨j, hj⟩ := hsOnly i hi
    have htI := (hcompare i).2
    have huI := (hcompare' i).1
    simp only [hj, evaluateProfile] at htI huI
    have hpos := (h t ht).2.2.2.1 i
    have e (r : ℝ) (hr : 0 < r) : s r i = r / x r i :=
      (eq_div_iff ((h r hr).2.2.2.1 i).ne').mpr (by simpa [mul_comm] using (h r hr).1 i)
    rw [e u hu, e t ht]
    have he : (u / x u i) / (t / x t i) = (x t i / x u i) / R := by
      dsimp [u]
      field_simp [ht.ne', hRp.ne', hpos.ne', ((h u hu).2.2.2.1 i).ne']
    rw [he]
    apply div_le_div_of_nonneg_right _ hRp.le
    apply (div_le_iff₀ ((h u hu).2.2.2.1 i)).mpr
    calc
      _ ≤ P * a j := htI
      _ ≤ P * (P * x u i) := mul_le_mul_of_nonneg_left huI hPp.le
      _ = _ := by ring

open scoped ENNReal

/- On the logarithmic parameter axis the bound for curvature is constant between
`d / H` and `d * H` and decays exponentially on each side. The factor `1 / t` below
accounts for integration in the original parameter. -/

private noncomputable def logWindow (n : ℕ) (H d t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt n * (min 1 (H * min (t / d) (d / t))) ^ (1 / 4 : ℝ) / t)

private lemma logWindow_measurable (n : ℕ) (H d : ℝ) : Measurable (logWindow n H d) := by
  unfold logWindow
  fun_prop

private lemma logWindow_integral_le (n : ℕ) {H d : ℝ} (hH : 1 ≤ H) (hd : 0 < d) :
    (∫⁻ t in Ioi (0 : ℝ), logWindow n H d t) ≤
      ENNReal.ofReal (Real.sqrt n * (8 + 2 * Real.log H)) := by
  let a := d / H
  let b := d * H
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have ha : 0 < a := div_pos hd hHp
  have hb : 0 < b := mul_pos hd hHp
  have hab : a ≤ b :=
    (div_le_self hd.le hH).trans (le_mul_of_one_le_right hd.le hH)
  have hlog : 0 ≤ Real.log (b / a) := Real.log_nonneg ((le_div_iff₀ ha).mpr (by simpa))
  have hquarter : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hcentral (t : ℝ) (ht : 0 < t) :
      logWindow n H d t ≤ ENNReal.ofReal (Real.sqrt n * t⁻¹) := by
    have hmin : 0 ≤ min 1 (H * min (t / d) (d / t)) :=
      le_min zero_le_one (mul_nonneg hHp.le (le_min (div_nonneg ht.le hd.le)
        (div_nonneg hd.le ht.le)))
    have hpow : (min 1 (H * min (t / d) (d / t))) ^ (1 / 4 : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hmin (min_le_left _ _) hquarter
    apply ENNReal.ofReal_le_ofReal
    rw [← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ ht.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
  have hlo (t : ℝ) (ht : 0 < t) :
      logWindow n H d t ≤ ENNReal.ofReal
        ((Real.sqrt n * a ^ (-(1 / 4 : ℝ))) * t ^ (-(3 / 4 : ℝ))) := by
    have hmin : 0 ≤ min 1 (H * min (t / d) (d / t)) :=
      le_min zero_le_one (mul_nonneg hHp.le (le_min (div_nonneg ht.le hd.le)
        (div_nonneg hd.le ht.le)))
    have hmin' : min 1 (H * min (t / d) (d / t)) ≤ t / a := by
      have he : t / a = H * (t / d) := by dsimp [a]; rw [div_div_eq_mul_div]; ring
      rw [he]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hHp.le)
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.sqrt n * (t / a) ^ (1 / 4 : ℝ) / t :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hmin hmin' hquarter) (Real.sqrt_nonneg _)) ht.le
      _ = _ := by
        rw [Real.div_rpow ht.le ha.le, Real.rpow_neg ha.le,
          show -(3 / 4 : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub_one ht.ne']
        ring
  have hhi (t : ℝ) (ht : 0 < t) :
      logWindow n H d t ≤ ENNReal.ofReal
        ((Real.sqrt n * b ^ (1 / 4 : ℝ)) * t ^ (-(5 / 4 : ℝ))) := by
    have hmin : 0 ≤ min 1 (H * min (t / d) (d / t)) :=
      le_min zero_le_one (mul_nonneg hHp.le (le_min (div_nonneg ht.le hd.le)
        (div_nonneg hd.le ht.le)))
    have hmin' : min 1 (H * min (t / d) (d / t)) ≤ b / t := by
      change _ ≤ (d * H) / t
      rw [mul_comm d H, mul_div_assoc]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hHp.le)
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.sqrt n * (b / t) ^ (1 / 4 : ℝ) / t :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hmin hmin' hquarter) (Real.sqrt_nonneg _)) ht.le
      _ = _ := by
        rw [Real.div_rpow hb.le ht.le, show -(5 / 4 : ℝ) = -(1 / 4 : ℝ) - 1 by norm_num,
          Real.rpow_sub_one ht.ne', Real.rpow_neg ht.le]
        ring
  have hlo' : (∫⁻ t in Ioc 0 a, logWindow n H d t) ≤ ENNReal.ofReal (Real.sqrt n * 4) := by
    let f (t : ℝ) := (Real.sqrt n * a ^ (-(1 / 4 : ℝ))) * t ^ (-(3 / 4 : ℝ))
    have hf : IntegrableOn f (Ioc 0 a) := by
      apply Integrable.const_mul
      rw [← IntegrableOn, integrableOn_Ioc_iff_integrableOn_Ioo,
        intervalIntegral.integrableOn_Ioo_rpow_iff ha]
      norm_num
    have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 a)] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' : 0 < t := ht.1
      dsimp [f]
      positivity
    calc
      _ ≤ ∫⁻ t in Ioc 0 a, ENNReal.ofReal (f t) :=
        setLIntegral_mono' measurableSet_Ioc fun t ht ↦ hlo t ht.1
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hf hn]
        unfold f
        rw [integral_const_mul, ← intervalIntegral.integral_of_le ha.le,
          integral_rpow (Or.inl (by norm_num)), show -(3 / 4 : ℝ) + 1 = 1 / 4 by norm_num,
          Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), sub_zero, Real.rpow_neg ha.le]
        congr 1
        field_simp [ne_of_gt (Real.rpow_pos_of_pos ha (1 / 4 : ℝ))]
  have hhi' : (∫⁻ t in Ioi b, logWindow n H d t) ≤ ENNReal.ofReal (Real.sqrt n * 4) := by
    let f (t : ℝ) := (Real.sqrt n * b ^ (1 / 4 : ℝ)) * t ^ (-(5 / 4 : ℝ))
    have hf : IntegrableOn f (Ioi b) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1) hb).const_mul _
    have hn : 0 ≤ᵐ[volume.restrict (Ioi b)] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := hb.trans ht
      dsimp [f]
      positivity
    calc
      _ ≤ ∫⁻ t in Ioi b, ENNReal.ofReal (f t) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht ↦ hhi t (hb.trans ht)
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hf hn]
        unfold f
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hb,
          show -(5 / 4 : ℝ) + 1 = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hb.le]
        congr 1
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hb (1 / 4 : ℝ))]
  have hs' : (∫⁻ t in Ioc a b, logWindow n H d t) ≤
      ENNReal.ofReal (Real.sqrt n * Real.log (b / a)) := by
    have hi : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume a b :=
      ContinuousOn.intervalIntegrable_of_Icc hab
        (continuousOn_id.inv₀ fun _ ht ↦ (ha.trans_le (mem_Icc.mp ht).1).ne')
    have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun t : ℝ ↦ Real.sqrt n * t⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (ha.trans ht.1).le)
    calc
      _ ≤ ∫⁻ t in Ioc a b, ENNReal.ofReal (Real.sqrt n * t⁻¹) :=
        setLIntegral_mono' measurableSet_Ioc fun t ht ↦ hcentral t (ha.trans ht.1)
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hi.1.const_mul _) hn,
          ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
          integral_inv_of_pos ha hb]
  rw [← Ioc_union_Ioi_eq_Ioi ha.le, ← Ioc_union_Ioi_eq_Ioi hab]
  refine (lintegral_union_le _ _ _).trans (add_le_add hlo' ((lintegral_union_le _ _ _).trans
    (add_le_add hs' hhi')))
      |>.trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have he : b / a = H ^ 2 := by
    dsimp [a, b]
    field_simp [hd.ne', hHp.ne']
  rw [he, Real.log_pow]
  congr 1
  push_cast
  ring

open scoped Matrix.Norms.L2Operator in
private lemma chiBar_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ chiBar A := by
  apply Real.sSup_nonneg
  rintro _ ⟨_, _, rfl⟩
  exact norm_nonneg _

private lemma window_width_bound {N K : ℝ} (hN : 1 ≤ N) (hK : 1 ≤ K) (B : ℝ)
    (hB : 2 ≤ B) (hNB : N ≤ B) (hKB : K ≤ B) :
    let P := 3 * N ^ 2 * K
    P ^ 2 ≤ B ^ (24 : ℕ) ∧
      (2 * N * (P ^ 2 + N * K * (1 + 2 * N))) * P ^ 2 ≤ B ^ (24 : ℕ) := by
  dsimp only
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hB₀ : 0 ≤ B := by linarith
  have hB₁ : 1 ≤ B := by linarith
  have hB₂ : 3 ≤ B ^ 2 := by nlinarith only [hB]
  have hP : 3 * N ^ 2 * K ≤ B ^ 5 := by
    calc
      _ ≤ B ^ 2 * B ^ 2 * B := by gcongr
      _ = _ := by ring
  have hP₂ : (3 * N ^ 2 * K) ^ 2 ≤ B ^ 10 := by
    calc
      _ ≤ (B ^ 5) ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨hP₂.trans (pow_le_pow_right₀ hB₁ (by decide)), ?_⟩
  have hM : 1 + 2 * N ≤ B ^ 3 := by
    calc
      _ ≤ 3 * B := by linarith
      _ ≤ B ^ 2 * B := by gcongr
      _ = _ := by ring
  have hSum : (3 * N ^ 2 * K) ^ 2 + N * K * (1 + 2 * N) ≤ B ^ 11 := by
    have hGram : N * K * (1 + 2 * N) ≤ B ^ 5 := by
      calc
        _ ≤ B * B * B ^ 3 := by gcongr
        _ = _ := by ring
    calc
      _ ≤ B ^ 10 + B ^ 10 := add_le_add hP₂ (hGram.trans (pow_le_pow_right₀ hB₁ (by decide)))
      _ = 2 * B ^ 10 := by ring
      _ ≤ B * B ^ 10 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ (B * B * B ^ 11) * B ^ 10 := by gcongr
    _ = B ^ 23 := by ring
    _ ≤ _ := pow_le_pow_right₀ hB₁ (by decide)

private lemma path_le_sum_windows {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hr : A.rank = m) (hn : 0 < n) {b : Fin m → ℝ} {c : Fin n → ℝ}
    {x s : ℝ → Fin n → ℝ} {y : ℝ → Fin m → ℝ}
    (h : ∀ t, 0 < t → IsCentralPathPoint A b c t (x t) (y t) (s t))
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (h₀t : t₀ ≤ t) :
    ENNReal.ofReal (curvature x s t / t) ≤
      ∑ j : Fin n × Fin n,
        logWindow n ((chiBar A + n + 1) ^ 24) (x t₀ j.1 * s t₀ j.2) t := by
  classical
  let P := 3 * (n : ℝ) ^ 2 * max 1 (chiBar A)
  let H := (chiBar A + (n : ℝ) + 1) ^ (24 : ℕ)
  let d (j : Fin n × Fin n) := x t₀ j.1 * s t₀ j.2
  have ht := ht₀.trans_le h₀t
  have hd (j) : 0 < d j := mul_pos ((h t₀ ht₀).2.2.2.1 j.1) ((h t₀ ht₀).2.2.2.2 j.2)
  have hbn := chiBar_nonneg A
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : 1 ≤ max 1 (chiBar A) := le_max_left _ _
  have hKp := zero_lt_one.trans_le hK
  have hPP : 1 ≤ P := by
    dsimp [P]
    have hN : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn₁]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hN]) hK
  have hP := zero_lt_one.trans_le hPP
  have hwidth := window_width_bound hn₁ hK (chiBar A + n + 1) (by linarith)
    (by linarith) (max_le (by linarith) (by linarith))
  have hPH : P ^ 2 ≤ H := hwidth.1
  have hHH : 0 < H := (sq_pos_of_ne_zero hP.ne').trans_le hPH
  let r (j : Fin n × Fin n) := min (t / d j) (d j / t)
  let i₀ : Fin n := ⟨0, hn⟩
  -- Maximizing this ratio picks a crossing nearest to t on the logarithmic axis.
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ r
    ⟨(i₀, i₀), Finset.mem_univ _⟩
  let e := r j
  have he : 0 < e := lt_min (div_pos ht (hd j)) (div_pos (hd j) ht)
  have htd : t₀ / t ≤ e := by
    have heq : (r (i₀, i₀)) = t₀ / t := by
      change min (t / (x t₀ i₀ * s t₀ i₀)) ((x t₀ i₀ * s t₀ i₀) / t) = _
      rw [(h t₀ ht₀).1 i₀]
      exact min_eq_right (((div_le_iff₀ ht).mpr (by simpa : t₀ ≤ 1 * t)).trans
        ((le_div_iff₀ ht₀).mpr (by simpa : 1 * t₀ ≤ t)))
    rw [← heq]
    exact hj _ (Finset.mem_univ _)
  have hκ : curvature x s t ≤ Real.sqrt n * (min 1 (H * e)) ^ (1 / 4 : ℝ) := by
    by_cases hsmall : H * e < 1
    swap
    · rw [min_eq_left (le_of_not_gt hsmall), Real.one_rpow, mul_one]
      exact curvature_le_sqrt_card h ht
    let R := (P ^ 2 * e)⁻¹
    have hRe : 0 < P ^ 2 * e := mul_pos (sq_pos_of_ne_zero hP.ne') he
    have hR : 1 < R := by
      exact (one_lt_inv₀ hRe).mpr
        ((mul_le_mul_of_nonneg_right hPH he.le).trans_lt hsmall)
    have hRp : 0 < R := zero_lt_one.trans hR
    have hRinv : R⁻¹ = P ^ 2 * e := inv_inv _
    have heR : e = 1 / (P ^ 2 * R) := by
      change e = 1 / (P ^ 2 * (P ^ 2 * e)⁻¹)
      field_simp [hP.ne', he.ne']
    have hP2 : 1 ≤ P ^ 2 := by nlinarith only [hPP]
    have h₀u : t₀ ≤ t / R := by
      rw [div_eq_mul_inv, hRinv]
      have htd' := (div_le_iff₀ ht).mp htd
      have hmul := mul_le_mul_of_nonneg_right hP2 (mul_nonneg ht.le he.le)
      nlinarith only [htd', hmul]
    have hsep (i k : Fin n) : x t₀ i ≤ (t / s t₀ k) / (P ^ 2 * R) ∨
        t / s t₀ k ≤ x t₀ i / (P ^ 2 * R) := by
      have hmin : min (t / (x t₀ i * s t₀ k)) ((x t₀ i * s t₀ k) / t) ≤ e :=
        hj (i, k) (Finset.mem_univ _)
      have hx := (h t₀ ht₀).2.2.2.1 i
      have hs := (h t₀ ht₀).2.2.2.2 k
      have hpr : 0 < P ^ 2 * R := mul_pos (sq_pos_of_ne_zero hP.ne') hRp
      rcases min_le_iff.mp hmin with hlow | hhigh
      · right
        have hh := (div_le_iff₀ (mul_pos hx hs)).mp hlow
        rw [heR, one_div, inv_mul_eq_div] at hh
        apply (le_div_iff₀ hpr).mpr
        apply le_of_mul_le_mul_right _ hs
        calc
          _ = t * (P ^ 2 * R) := by field_simp [hs.ne']
          _ ≤ _ := (le_div_iff₀ hpr).mp hh
      · left
        have hh := (div_le_iff₀ ht).mp hhigh
        rw [heR, one_div, inv_mul_eq_div] at hh
        apply (le_div_iff₀ hpr).mpr
        apply (le_div_iff₀ hs).mpr
        linarith only [(le_div_iff₀ hpr).mp hh]
    obtain ⟨L, hgap, hL, hS⟩ := path_separation_of_thresholds hr h ht₀ h₀u ht hR P hPP rfl hsep
    have hdecay := curvature_pow_four_le_of_separation hr h (ht₀.trans_le h₀u)
      (div_le_self ht.le hR.le) hR (div_nonneg (sq_nonneg P) hRp.le) L hgap hL hS
    have hbound : curvature x s t ^ 4 ≤ (n : ℝ) ^ 2 * (H * e) := by
      calc
        _ ≤ 2 * (n : ℝ) ^ 3 * (P ^ 2 / R +
            (n : ℝ) * max 1 (chiBar A) * (1 + 2 * n) / R) := hdecay
        _ = (n : ℝ) ^ 2 * ((2 * (n : ℝ) * (P ^ 2 +
            (n : ℝ) * max 1 (chiBar A) * (1 + 2 * n))) * P ^ 2 * e) := by
          simp only [div_eq_mul_inv, hRinv]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hwidth.2 he.le) (sq_nonneg _)
    rw [min_eq_right hsmall.le]
    have heq : ((H * e) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = H * e := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hHH.le he.le)]
      norm_num
    have hcurv : 0 ≤ curvature x s t := Real.sqrt_nonneg _
    apply (pow_le_pow_iff_left₀ hcurv (by positivity) (by decide : 4 ≠ 0)).mp
    rw [mul_pow, heq]
    have hnPow : Real.sqrt n ^ (4 : ℕ) = (n : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
    rwa [hnPow]
  have hi : ENNReal.ofReal (curvature x s t / t) ≤ logWindow n H (d j) t :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hκ ht.le)
  exact hi.trans (Finset.single_le_sum (f := fun j ↦ logWindow n H (d j) t)
    (fun _ _ ↦ bot_le) (Finset.mem_univ j))

private lemma integral_unscaled {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hr : A.rank = m) (hn : 0 < n) {b : Fin m → ℝ} {c : Fin n → ℝ}
    {x s : ℝ → Fin n → ℝ} {y : ℝ → Fin m → ℝ}
    (h : ∀ t, 0 < t → IsCentralPathPoint A b c t (x t) (y t) (s t)) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (curvature x s t / t)) ≤
      ENNReal.ofReal ((n : ℝ) ^ 2 * Real.sqrt n * (8 + 48 * Real.log (chiBar A + n + 1))) := by
  let H := (chiBar A + (n : ℝ) + 1) ^ (24 : ℕ)
  have hH : 1 ≤ H :=
    one_le_pow₀ (le_add_of_nonneg_left (add_nonneg (chiBar_nonneg A) (Nat.cast_nonneg n)))
  have hbound (t₀ : ℝ) (ht₀ : 0 < t₀) :
      (∫⁻ t in Ioi t₀, ENNReal.ofReal (curvature x s t / t)) ≤
        ENNReal.ofReal ((n : ℝ) ^ 2 * (Real.sqrt n * (8 + 2 * Real.log H))) := by
    let d (j : Fin n × Fin n) := x t₀ j.1 * s t₀ j.2
    have hd (j) : 0 < d j := mul_pos ((h t₀ ht₀).2.2.2.1 j.1) ((h t₀ ht₀).2.2.2.2 j.2)
    calc
      _ ≤ ∫⁻ t in Ioi t₀, ∑ j : Fin n × Fin n, logWindow n H (d j) t :=
        setLIntegral_mono' measurableSet_Ioi fun t ht ↦ path_le_sum_windows hr hn h ht₀ ht.le
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ∑ j : Fin n × Fin n, logWindow n H (d j) t :=
        lintegral_mono_set (Ioi_subset_Ioi ht₀.le)
      _ = ∑ j : Fin n × Fin n, ∫⁻ t in Ioi (0 : ℝ), logWindow n H (d j) t :=
        lintegral_finsetSum _ fun j _ ↦ logWindow_measurable n H (d j)
      _ ≤ ∑ _j : Fin n × Fin n, ENNReal.ofReal (Real.sqrt n * (8 + 2 * Real.log H)) :=
        Finset.sum_le_sum fun j _ ↦ logWindow_integral_le n hH (hd j)
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by
          have := Real.log_nonneg hH
          positivity)]
        congr 1
        simp [pow_two]
  let r (k : ℕ) : ℝ := 1 / (k + 1)
  have hrpos (k) : 0 < r k := by dsimp [r]; positivity
  have hranti : Antitone r := by
    intro j k hjk
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hjk) 1)
  have hd : Directed (· ⊆ ·) fun k ↦ Ioi (r k) := by
    intro j k
    exact ⟨max j k, Ioi_subset_Ioi (hranti (le_max_left j k)),
      Ioi_subset_Ioi (hranti (le_max_right j k))⟩
  have hUnion : (⋃ k : ℕ, Ioi (r k)) = Ioi (0 : ℝ) := by
    ext t
    rw [mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      exact (hrpos k).trans (mem_Ioi.mp hk)
    · intro ht
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (mem_Ioi.mp ht)
      exact ⟨k, hk⟩
  rw [← hUnion, setLIntegral_iUnion_of_directed _ hd]
  refine iSup_le fun k ↦ (hbound _ (hrpos k)).trans_eq ?_
  unfold H
  rw [Real.log_pow]
  congr 1
  push_cast
  ring

private lemma curvature_dimension_one {m : ℕ} {A : Matrix (Fin m) (Fin 1) ℝ}
    {b : Fin m → ℝ} {c : Fin 1 → ℝ} {x s : ℝ → Fin 1 → ℝ} {y : ℝ → Fin m → ℝ}
    (h : ∀ t, 0 < t → IsCentralPathPoint A b c t (x t) (y t) (s t))
    {t : ℝ} (ht : 0 < t) : curvature x s t = 0 := by
  by_cases hx : DifferentiableAt ℝ x t
  · by_cases hs : DifferentiableAt ℝ s t
    · obtain ⟨hp, hq, _⟩ := path_deriv_identities h ht hx hs
      have ho := hq _ hp
      rw [dotProduct, Fin.sum_univ_one] at ho
      simp [curvature, mul_assoc, ho]
    · simp [curvature, deriv_zero_of_not_differentiableAt hs]
  · simp [curvature, deriv_zero_of_not_differentiableAt hx]

private noncomputable def boundConstant : ℝ := 100 + 8 / Real.log 2

private lemma integral_le_chiBar {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hr : A.rank = m) (hn : 2 ≤ n) {b : Fin m → ℝ} {c : Fin n → ℝ}
    {x s : ℝ → Fin n → ℝ} {y : ℝ → Fin m → ℝ}
    (h : ∀ t, 0 < t → IsCentralPathPoint A b c t (x t) (y t) (s t)) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (curvature x s t / t)) ≤
      ENNReal.ofReal (boundConstant * (n : ℝ) ^ (7 / 2 : ℝ) * Real.log (chiBar A + n)) := by
  have hn' : 0 < n := by omega
  refine (integral_unscaled hr hn' h).trans (ENNReal.ofReal_le_ofReal ?_)
  let B := chiBar A + (n : ℝ)
  have hB : 2 ≤ B := by
    have hchi := chiBar_nonneg A
    have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [B]
    linarith
  have hlog : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogB : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) hB
  have hlog' : Real.log (B + 1) ≤ 2 * Real.log B := by
    have hh := Real.log_le_log (show 0 < B + 1 by linarith)
      (show B + 1 ≤ B ^ (2 : ℕ) by nlinarith only [hB])
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hlog'' : 8 + 48 * Real.log (B + 1) ≤ boundConstant * Real.log B := by
    dsimp [boundConstant]
    have hl := mul_le_mul_of_nonneg_left hlogB (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hlog2.le)
    rw [div_mul_cancel₀ _ hlog2.ne'] at hl
    nlinarith only [hl, hlog', hlog]
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  have hpow : (n : ℝ) ^ 2 * Real.sqrt n ≤ (n : ℝ) ^ (7 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add (Nat.cast_pos.mpr hn')]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  change (n : ℝ) ^ 2 * Real.sqrt n * (8 + 48 * Real.log (B + 1)) ≤
    boundConstant * (n : ℝ) ^ (7 / 2 : ℝ) * Real.log B
  calc
    _ ≤ (n : ℝ) ^ 2 * Real.sqrt n * (boundConstant * Real.log B) :=
      mul_le_mul_of_nonneg_left hlog'' (by positivity)
    _ ≤ (n : ℝ) ^ (7 / 2 : ℝ) * (boundConstant * Real.log B) :=
      mul_le_mul_of_nonneg_right hpow (by dsimp [boundConstant]; positivity)
    _ = _ := by ring

/--
Resolved true: Monteiro and Tsuchiya prove `F(∞, 0) = I(0, ∞) ≤ O(n^{3.5} log(χ̄*_A + n))`, the
conjectured bound. Source: Oberwolfach Report 2/2005, Optimization and Applications (Oberwolfach,
2005), DOI 10.4171/OWR/2005/02, pp. 121-124 (T. Tsuchiya, joint with R. D. C. Monteiro); resolution:
R. D. C. Monteiro and T. Tsuchiya, A strong bound on the integral of the central path curvature and
its relationship with the iteration-complexity of primal-dual path-following LP algorithms, Math.
Program. 115 (2008), 105-149, DOI 10.1007/s10107-007-0141-5 (preprint Optimization Online
2005/09/1221), §2.1: assumptions A.1 (strictly feasible primal and dual) and A.2 (rows of A linearly
independent), curvature κ(ν) = ‖ν ẋ(ν) ṡ(ν)‖^{1/2} (7) with the Euclidean norm, I(ν_f, ν_i) = ∫
κ(ν)/ν dν (10), Prop. 2.3(b) (χ̄_A = max ‖G⁻¹A‖ over m × m nonsingular submatrices); Theorem 2.4:
I(0, ∞) ≤ O(n^{3.5} log(χ̄*_A + n)) with χ̄*_A = inf {χ̄_{AD} : D positive diagonal}; Lemma 2.1(ii):
if κ vanishes somewhere it vanishes everywhere (the case excluded by A.3, where the integral is 0),
https://optimization-online.org/wp-content/uploads/2005/09/1221.pdf.
-/
public theorem curvatureIntegralBigO_holds : curvatureIntegralBigO := by
  refine ⟨boundConstant, ?_, ?_⟩
  · have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold boundConstant
    positivity
  intro m n A b c hA x s y hp
  by_cases hn : 2 ≤ n
  swap
  · have hzero (t : ℝ) (ht : 0 < t) : curvature x s t = 0 := by
      rcases n with _ | _ | n
      · simp [curvature]
      · exact curvature_dimension_one hp ht
      · omega
    have hz : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (curvature x s t / t)) = 0 := by
      calc
        _ = ∫⁻ _t in Ioi (0 : ℝ), (0 : ℝ≥0∞) := by
          apply setLIntegral_congr_fun measurableSet_Ioi
          intro t ht
          simp [hzero t ht]
        _ = _ := lintegral_zero
    rw [hz]
    exact bot_le
  let S : Set ℝ := {r | ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧
    r = chiBar (A * diagonal d)}
  have hs : S.Nonempty := ⟨_, (fun _ ↦ 1), fun _ ↦ one_pos, rfl⟩
  have hnonneg (r) (hr : r ∈ S) : 0 ≤ r := by
    obtain ⟨d, _, rfl⟩ := hr
    exact chiBar_nonneg _
  have hb : BddBelow S := ⟨0, fun r hr ↦ hnonneg r hr⟩
  have hInf : 0 ≤ sInf S := Real.sInf_nonneg hnonneg
  let I := ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (curvature x s t / t)
  let F (r : ℝ) := ENNReal.ofReal (boundConstant * (n : ℝ) ^ (7 / 2 : ℝ) *
    Real.log (max 0 r + n))
  have hcont : Continuous F := by
    refine ENNReal.continuous_ofReal.comp (continuous_const.mul (Continuous.log ?_ ?_))
    · exact (continuous_const.max continuous_id).add continuous_const
    · intro r
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      exact (add_pos_of_nonneg_of_pos (le_max_left _ _) hn').ne'
  have hle : S ⊆ {r | I ≤ F r} := by
    intro r hr
    obtain ⟨d, hd, rfl⟩ := hr
    have hdet : IsUnit (diagonal d).det := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (hd i).ne'))
    have hrank : (A * diagonal d).rank = m :=
      (rank_mul_eq_left_of_isUnit_det _ _ hdet).trans hA.1
    have hscaled (t : ℝ) (ht : 0 < t) :=
      centralPoint_diagonalScale (hp t ht) d hd
    have hh := integral_le_chiBar hrank hn hscaled
    change I ≤ F (chiBar (A * diagonal d))
    simpa only [curvature_diagonalScale d hd, F, max_eq_right (chiBar_nonneg _)] using hh
  have hclosed : IsClosed {r | I ≤ F r} := isClosed_le continuous_const hcont
  have hfinal := closure_minimal hle hclosed (csInf_mem_closure hs hb)
  change I ≤ F (sInf S) at hfinal
  dsimp only [F] at hfinal
  rw [max_eq_right hInf] at hfinal
  exact hfinal

end MathlibExt.Analysis.CentralPathCurvatureIntegralOWR783Problem004Wanted
