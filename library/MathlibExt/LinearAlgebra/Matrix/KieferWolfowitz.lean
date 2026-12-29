/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import MathlibExt.Analysis.Matrix.InverseLogDetDerivative
import MathlibExt.LinearAlgebra.Matrix.LogDetTrace

/-!
# D- and G-optimality in finite experimental design

A design assigns nonnegative weights of total mass one to finitely many real regressors. Its
information matrix is their weighted sum of outer products. The determinant criterion compares
all designs, including singular ones. The maximum-variance criterion compares only designs with
invertible information. For a spanning family the two criteria have the same optimizers.
-/

open Matrix Finset

namespace OptimalDesign

variable {ι : Type*} [Fintype ι] {d : ℕ}

private abbrev Prob (w : ι → ℝ) := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- **Information matrix of a finite weighted family.**
Given real vectors $x_i$ and weights $w_i$, this is the weighted sum of the outer products
$x_i x_i^\top$. Probability designs use nonnegative weights summing to one.

Source: T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
[Chapter 21](https://doi.org/10.1017/9781108571401.027), §21.1, (21.2),
[authors' free edition, p. 267](https://tor-lattimore.com/downloads/book/book.pdf#page=276). -/
@[expose] public noncomputable def informationMatrix (x : ι → Fin d → ℝ) (w : ι → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i, w i • vecMulVec (x i) (x i)

/-- **Prediction sensitivity at one design point.**
For nonsingular information $M(w)$, this is the quadratic form $x_i^\top M(w)^{-1}x_i$.
The expression uses Mathlib's matrix inverse; the optimality theorems use this quantity only
for nonsingular designs.

Source: T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
[Chapter 21](https://doi.org/10.1017/9781108571401.027), §21.1, (21.2),
[authors' free edition, p. 267](https://tor-lattimore.com/downloads/book/book.pdf#page=276). -/
@[expose] public noncomputable def sensitivity (x : ι → Fin d → ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  x i ⬝ᵥ ((informationMatrix x w)⁻¹ *ᵥ x i)

private abbrev Dopt (x : ι → Fin d → ℝ) (w : ι → ℝ) :=
  ∀ v, Prob v → (informationMatrix x v).det ≤ (informationMatrix x w).det

end OptimalDesign

namespace OptimalDesign

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- **The trace of a matrix times an outer product is its quadratic form.** For a real
$d \times d$ matrix $A$ and $z \in \mathbb R^d$, $\operatorname{tr}(A z z^\top) = z^\top A z$.

Source: derived here. -/
public theorem trace_outer (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) :
    (A * vecMulVec z z).trace = z ⬝ᵥ (A *ᵥ z) := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- The trace against another design's information matrix is its weighted sum of leverages. -/
private theorem trace_info (x : ι → Fin d → ℝ) (w v : ι → ℝ) :
    ((informationMatrix x w)⁻¹ * informationMatrix x v).trace = ∑ i, v i * sensitivity x w i := by
  change ((informationMatrix x w)⁻¹ * ∑ i, v i • vecMulVec (x i) (x i)).trace = _
  rw [Matrix.mul_sum, trace_sum]
  simp only [Matrix.mul_smul, trace_smul, trace_outer, smul_eq_mul, sensitivity]

/-- **At weights with invertible information matrix, the weighted sensitivities sum to the
dimension.** Let $x_i \in \mathbb R^d$ for $i$ in a finite set and let $w_i$ be real weights, which
need not be nonnegative nor sum to $1$, whose information matrix $M(w) = \sum_i w_i x_i x_i^\top$ is
invertible. Then $\sum_i w_i \, x_i^\top M(w)^{-1} x_i = d$.

Source: a step of the proof of T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Cambridge
University Press (2020), Chapter 21, §21.1, Theorem 21.1, there for probability designs. -/
public theorem sum_lev (x : ι → Fin d → ℝ) (w : ι → ℝ) (hM : IsUnit (informationMatrix x w)) :
    ∑ i, w i * sensitivity x w i = (d : ℝ) := by
  rw [← trace_info x w w, nonsing_inv_mul _ ((informationMatrix x w).isUnit_iff_isUnit_det.mp hM),
    trace_one, Fintype.card_fin]

/-- Nonnegative design weights yield a positive semidefinite information matrix. -/
private theorem info_psd (x : ι → Fin d → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (informationMatrix x w).PosSemidef := by
  unfold informationMatrix
  refine posSemidef_sum univ fun i _ => ?_
  simpa only [star_trivial] using (posSemidef_vecMulVec_self_star (x i)).smul (hw i)

end OptimalDesign

namespace OptimalDesign

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The uniform design of a nonempty spanning family has positive-definite information. -/
private theorem exists_posDef_design [Nonempty ι] (x : ι → Fin d → ℝ)
    (hx : Submodule.span ℝ (Set.range x) = ⊤) : ∃ w, Prob w ∧ (informationMatrix x w).PosDef := by
  classical
  let w : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw (i : ι) : 0 < w i := inv_pos.mpr hc
  refine ⟨w, ⟨fun i ↦ (hw i).le, by simp [w, nsmul_eq_mul, hc.ne']⟩, ?_⟩
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · refine Matrix.IsHermitian.ext fun j k ↦ ?_
    simp [informationMatrix, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, mul_comm]
  intro v hv
  have hdetect : ∃ i, v ⬝ᵥ x i ≠ 0 := by
    by_contra! h
    have hker : Submodule.span ℝ (Set.range x) ≤ LinearMap.ker (dotProductBilin ℝ ℝ v) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact h i
    rw [hx] at hker
    exact hv (dotProduct_self_eq_zero.mp (hker (Submodule.mem_top : v ∈ ⊤)))
  obtain ⟨i, hi⟩ := hdetect
  have hquad : v ⬝ᵥ (informationMatrix x w *ᵥ v) = ∑ j, w j * (v ⬝ᵥ x j) ^ 2 := by
    rw [informationMatrix, Matrix.sum_mulVec, dotProduct_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMulVec,
      smul_dotProduct, dotProduct_comm (x j) v, pow_two, smul_eq_mul, smul_eq_mul]
  rw [star_trivial, hquad]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg _))
    ⟨i, mem_univ i, mul_pos (hw i) (sq_pos_of_ne_zero hi)⟩

end OptimalDesign

namespace OptimalDesign

variable {ι : Type*} [Fintype ι] {d : ℕ}

private theorem isCompact_prob : IsCompact {w : ι → ℝ | Prob w} := by
  have hset : {w : ι → ℝ | Prob w} =
      Set.Icc 0 1 ∩ {w : ι → ℝ | ∑ i, w i = 1} := by
    ext w
    constructor
    · rintro ⟨hn, hs⟩
      refine ⟨⟨hn, fun i ↦ ?_⟩, hs⟩
      calc w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ ↦ hn j) (Finset.mem_univ i)
           _ = 1 := hs
    · rintro ⟨⟨hn, -⟩, hs⟩
      exact ⟨hn, hs⟩
  rw [hset]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

/-- A positive-definite feasible design guarantees a nonsingular global determinant maximizer. -/
private theorem exists_isUnit_dopt (x : ι → Fin d → ℝ)
    (h : ∃ v, Prob v ∧ (informationMatrix x v).PosDef) :
    ∃ w, Prob w ∧ IsUnit (informationMatrix x w) ∧ Dopt x w := by
  obtain ⟨v, hv, hpd⟩ := h
  have hc : Continuous (informationMatrix x) := by
    unfold informationMatrix
    exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  obtain ⟨w, hw, hmax⟩ := isCompact_prob.exists_isMaxOn ⟨v, hv⟩ hc.matrix_det.continuousOn
  have hopt : Dopt x w := isMaxOn_iff.mp hmax
  have hpos : 0 < (informationMatrix x w).det := hpd.det_pos.trans_le (hopt v hv)
  exact ⟨w, hw, (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hpos.ne'), hopt⟩

end OptimalDesign

namespace OptimalDesign

open Filter Set
open scoped Topology Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] {d : ℕ} {x : ι → Fin d → ℝ} {w : ι → ℝ}

/-- Every design point has leverage at most the dimension at a nonsingular D-optimal design. -/
private theorem lev_le_dim_of_dopt (hw : Prob w) (hM : IsUnit (informationMatrix x w))
    (hd : Dopt x w) :
    ∀ i, sensitivity x w i ≤ (d : ℝ) := by
  classical
  let M := informationMatrix x w
  have hpos : 0 < M.det := ((info_psd x w hw.1).posDef_iff_isUnit.mpr hM).det_pos
  intro i
  let B := vecMulVec (x i) (x i)
  let C (t : ℝ) := M + t • (B - M)
  have hC0 : C 0 = M := by simp [C]
  -- Moving mass towards the point `i` realizes the entire feasible segment.
  have hmax (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : (C t).det ≤ M.det := by
    let v (j : ι) := (1 - t) * w j + if j = i then t else 0
    have hv : Prob v := by
      constructor
      · intro j
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hw.1 j))
          (by split <;> simp_all)
      · simp [v, sum_add_distrib, ← mul_sum, hw.2]
    have heq : informationMatrix x v = C t := by
      simp only [informationMatrix, v, add_smul, mul_smul, ite_smul, zero_smul, sum_add_distrib,
        ← Finset.smul_sum, sum_ite_eq', Finset.mem_univ, ite_true]
      change (1 - t) • M + t • B = M + t • (B - M)
      rw [sub_smul, one_smul, smul_sub]
      abel
    exact heq ▸ hd v hv
  have hC : HasDerivAt C (B - M) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const (B - M)).const_add M)
  have hlog := Matrix.hasDerivAt_logDet_curve hC (hC0 ▸ hM : IsUnit (C 0))
  have hdet : ContinuousAt (fun t => (C t).det) 0 :=
    (continuous_id.matrix_det.continuousAt.comp hC.continuousAt)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (C t).det :=
    hdet.eventually (lt_mem_nhds (hC0 ▸ hpos : 0 < (C 0).det))
  -- Near zero the determinant is positive, so log preserves the feasible upper bound.
  have hs : ((C 0)⁻¹ * (B - M)).trace ≤ 0 := by
    apply le_of_tendsto hlog.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      mem_nhdsWithin_of_mem_nhds hnear] with t ht ht' hpt
    simp only [zero_add, smul_eq_mul]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht))
    exact sub_nonpos.mpr (Real.log_le_log hpt (hC0 ▸ hmax t ht.le ht'.le))
  rw [hC0, mul_sub, trace_sub, Matrix.nonsing_inv_mul M ((M.isUnit_iff_isUnit_det).mp hM),
    trace_one, Fintype.card_fin, trace_outer] at hs
  exact sub_nonpos.mp hs

end OptimalDesign

namespace OptimalDesign

/-- A positive definite design whose leverage scores are bounded by the dimension
maximizes the information determinant among all probability designs. -/
private theorem dopt_of_lev_le {ι : Type*} [Fintype ι] {d : ℕ}
    {x : ι → Fin d → ℝ} {w : ι → ℝ}
    (hM : (informationMatrix x w).PosDef) (hlev : ∀ i, sensitivity x w i ≤ (d : ℝ)) :
    Dopt x w := by
  intro v hv
  by_cases hzero : (informationMatrix x v).det = 0
  · simpa only [hzero] using hM.det_pos.le
  have hN := (info_psd x v hv.1).posDef_iff_det_ne_zero.mpr hzero
  have htr : ((informationMatrix x w)⁻¹ * informationMatrix x v).trace ≤ (d : ℝ) := calc
    _ = ∑ i, v i * sensitivity x w i := trace_info x w v
    _ ≤ ∑ i, v i * (d : ℝ) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlev i) (hv.1 i)
    _ = (d : ℝ) := by rw [← sum_mul, hv.2, one_mul]
  have hlog := hM.inv.log_det_mul_le_trace hN
  rw [Fintype.card_fin] at hlog
  have hratio := (Real.log_nonpos_iff (mul_nonneg hM.inv.det_pos.le hN.det_pos.le)).mp
    (hlog.trans (sub_nonpos.mpr htr))
  apply le_of_not_gt
  intro hlt
  apply hratio.not_gt
  calc
    1 = (informationMatrix x w)⁻¹.det * (informationMatrix x w).det :=
      ((informationMatrix x w).det_nonsing_inv_mul_det (isUnit_iff_ne_zero.mpr hM.det_pos.ne')).symm
    _ < (informationMatrix x w)⁻¹.det * (informationMatrix x v).det :=
      mul_lt_mul_of_pos_left hlt hM.inv.det_pos

end OptimalDesign

namespace OptimalDesign
variable {ι : Type*} [Fintype ι] {d : ℕ} {x : ι → Fin d → ℝ} {w : ι → ℝ}

private theorem support_eq (hw : Prob w) (hM : IsUnit (informationMatrix x w))
    (h : ∀ i, sensitivity x w i ≤ (d : ℝ)) {i : ι} (hi : 0 < w i) : sensitivity x w i = d := by
  have hsum : ∑ j, w j * ((d : ℝ) - sensitivity x w j) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw.2, one_mul, sum_lev x w hM, sub_self]
  have hh := (sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hw.1 j) (sub_nonneg.mpr (h j)))).mp hsum i (mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hi.ne')).symm

private theorem dim_le_max (hw : Prob w) (hM : IsUnit (informationMatrix x w)) :
    (d : ℝ) ≤ ⨆ i, sensitivity x w i := by
  calc
    (d : ℝ) = ∑ i, w i * sensitivity x w i := (sum_lev x w hM).symm
    _ ≤ ∑ i, w i * (⨆ j, sensitivity x w j) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range _).bddAbove i) (hw.1 i)
    _ = ⨆ i, sensitivity x w i := by rw [← sum_mul, hw.2, one_mul]

/-- **Sensitivity certificate for determinant-optimal finite designs.**
Let $w$ be probability weights on a finite family $x_i\in\mathbb R^d$, with nonsingular
information matrix $M=\sum_i w_i x_i x_i^\top$. The design maximizes the determinant over all
probability weights precisely when every sensitivity $x_i^\top M^{-1}x_i$ is at most $d$.
No inverse of a competing information matrix is required in this determinant comparison.

Source: T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
[Chapter 21](https://doi.org/10.1017/9781108571401.027), §21.1, Theorem 21.1 and its proof
([authors' free edition, pp. 268–269](https://tor-lattimore.com/downloads/book/book.pdf#page=277)).
They credit Kiefer and Wolfowitz (1960) in §21.3; the original theorem was not read. -/
public theorem det_maximal_iff_sensitivity_le
    (hw : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) (hM : IsUnit (informationMatrix x w)) :
    (∀ v, ((∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1) →
      (informationMatrix x v).det ≤ (informationMatrix x w).det) ↔
      ∀ i, sensitivity x w i ≤ (d : ℝ) :=
  ⟨lev_le_dim_of_dopt hw hM, dopt_of_lev_le ((info_psd x w hw.1).posDef_iff_isUnit.mpr hM)⟩

/-- **Equality on the support of a finite determinant-optimal design.**
For a nonsingular determinant-maximizing probability design on a finite family in $\mathbb R^d$,
every point of positive weight has sensitivity exactly $d$. No equality is claimed at all
points of zero weight.

Source: T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
[Chapter 21](https://doi.org/10.1017/9781108571401.027), §21.1, proof of Theorem 21.1 after
(21.6), [authors' free edition, p. 269](https://tor-lattimore.com/downloads/book/book.pdf#page=278).
They credit the equivalence theorem to Kiefer and Wolfowitz (1960) in §21.3; the original
theorem was not read. -/
public theorem sensitivity_eq_dim_of_pos_weight
    (hw : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) (hM : IsUnit (informationMatrix x w))
    (hd : ∀ v, ((∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1) →
      (informationMatrix x v).det ≤ (informationMatrix x w).det)
    {i : ι} (hi : 0 < w i) : sensitivity x w i = d :=
  support_eq hw hM (lev_le_dim_of_dopt hw hM hd) hi

/-- **D- and G-optimality for a finite spanning family of regressors.**
Let $x_i\in\mathbb R^d$ be a nonempty finite family spanning $\mathbb R^d$. Some nonsingular
probability design maximizes the information determinant and has maximum sensitivity $d$.
For any nonsingular probability design, maximizing the determinant over all designs is
equivalent to minimizing the maximum sensitivity over all nonsingular designs. Singular
competitors are allowed on the determinant side; no variance is assigned to them on the
inverse-matrix side.

Source: T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
[Chapter 21](https://doi.org/10.1017/9781108571401.027), §21.1, Theorem 21.1,
[authors' free edition, p. 268](https://tor-lattimore.com/downloads/book/book.pdf#page=277),
attributed in §21.3 to Kiefer and Wolfowitz (1960), whose theorem was not read in the original.
The book states the result for compact spanning sets and gives the finite-set proof. Its
additional sparse-support existence bound is not asserted here. -/
public theorem kieferWolfowitz [Nonempty ι] (x : ι → Fin d → ℝ)
    (hx : Submodule.span ℝ (Set.range x) = ⊤) :
    (∃ u : ι → ℝ, ((∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1) ∧ IsUnit (informationMatrix x u) ∧
      (∀ v, ((∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1) →
        (informationMatrix x v).det ≤ (informationMatrix x u).det) ∧
      (⨆ i, sensitivity x u i) = (d : ℝ)) ∧
    ∀ w : ι → ℝ, ((∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) → IsUnit (informationMatrix x w) →
      ((∀ v, ((∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1) →
        (informationMatrix x v).det ≤ (informationMatrix x w).det) ↔
        ∀ v, ((∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1) → IsUnit (informationMatrix x v) →
          (⨆ i, sensitivity x w i) ≤ ⨆ i, sensitivity x v i) := by
  obtain ⟨u, hu, hU, hD⟩ := exists_isUnit_dopt x (exists_posDef_design x hx)
  have heq : (⨆ i, sensitivity x u i) = (d : ℝ) :=
    le_antisymm (ciSup_le (lev_le_dim_of_dopt hu hU hD)) (dim_le_max hu hU)
  refine ⟨⟨u, hu, hU, hD, heq⟩, ?_⟩
  intro w hw hW
  constructor
  · intro hd v hv hV
    exact (ciSup_le (lev_le_dim_of_dopt hw hW hd)).trans (dim_le_max hv hV)
  · intro hg
    have hwle := hg u hu hU
    rw [heq] at hwle
    apply dopt_of_lev_le ((info_psd x w hw.1).posDef_iff_isUnit.mpr hW)
    exact fun i => (le_ciSup (Set.finite_range _).bddAbove i).trans hwle

end OptimalDesign
