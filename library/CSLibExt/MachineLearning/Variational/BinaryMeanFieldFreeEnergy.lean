/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Variational.MeanFieldFixedPoint
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.InnerProductSpace.Calculus
import MathlibExt.Analysis.Convex.FirstOrderCondition

/-!
# The quadratic binary mean-field free energy

For `t ∈ [-1, 1]`, `spinEntropy t` is the entropy `H(t)` of a `±1` variable with mean `t`. For
a real `d × d` matrix `U` and `h ∈ ℝ^d`, `freeEnergy U h` is the quadratic binary mean-field
free energy `F(m) = -∑ i, H (m i) - ⟪m, U m⟫ / 2 - ⟪h, m⟫`, and `openCube d` is the open cube
`(-1, 1)^d`.

Main result:

* `freeEnergy_gradient_hessian_unique_critical_point`: for symmetric `U` whose operator norm for
  the Euclidean norm satisfies `‖U‖ ≤ a < 1`, `H` is continuous on `[-1, 1]` and vanishes at
  `±1`; on the open cube, `F` is smooth with gradient `artanh m - U m - h`, its gradient map has
  derivative `diag ((1 - m i ^ 2)⁻¹) - U ≥ (1 - a) • 1`, and `F` is `(1 - a)`-strongly convex;
  and `F` has exactly one critical point in the open cube, which is the unique fixed point of the
  mean-field map `m ↦ tanh (U m + h)` (`meanFieldMap`) and the unique minimizer of `F` over the
  open cube.

The fixed point comes from `existsUnique_meanFieldMap_eq_self` (Banach's fixed-point theorem)
and `meanFieldMap_eq_self_iff`. A critical point is a minimizer because `F` is convex
(`MathlibExt.Analysis.Convex.FirstOrderCondition.isMinOn_of_hasFDerivAt_eq_zero`), and a
minimizer is a critical point because the cube is open.

## References

* [S. Mei and Y. Wu, *Deep networks as denoising algorithms: sample-efficient learning of
  diffusion models in high-dimensional graphical models* (arXiv:2309.11420v1, §3, pp. 5 and 9,
  and Appendices B.1 and C.1, pp. 29 and 33)][mei2023denoising]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Variational.BinaryMeanField

open Real Set Filter Topology
open scoped ContDiff MatrixOrder RealInnerProductSpace

/-- **Entropy of a $\pm 1$ variable with mean $t$.** For real $t$,
$$H(t) = -\frac{1 + t}{2} \log \frac{1 + t}{2} - \frac{1 - t}{2} \log \frac{1 - t}{2},$$
the binary entropy of $(1 + t) / 2$: for $t \in [-1, 1]$, the binary entropy, in nats, of the
probability $(1 + t) / 2$ that a $\pm 1$ variable with mean $t$ takes the value $+1$. Here $\log$
is the natural logarithm extended by $\log 0 = 0$, so that $0 \log 0 = 0$, and by
$\log x = \log |x|$ for $x < 0$.

Source: [S. Mei and Y. Wu, *Deep networks as denoising algorithms: sample-efficient learning of
diffusion models in high-dimensional graphical models*
(arXiv:2309.11420v1, §3, p. 5)][mei2023denoising], where this function is $h_{\mathrm{bin}}$. -/
noncomputable def spinEntropy (t : ℝ) : ℝ :=
  binEntropy ((1 + t) / 2)

/-- **The open cube** $(-1, 1)^d$: the set of $m$ in the Euclidean space $\mathbb{R}^d$ with
$-1 < m_i < 1$ for every coordinate $i$. -/
def openCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {m | ∀ i, m i ∈ Ioo (-1) 1}

/-- **Free energy of a binary mean-field model with quadratic coupling.** For a real
$d \times d$ matrix $U$ and $h \in \mathbb{R}^d$, the function on the Euclidean space
$\mathbb{R}^d$
$$F(m) = -\sum_{i} H(m_i) - \tfrac{1}{2} \langle m, U m \rangle - \langle h, m \rangle,$$
where $H(t)$ is the entropy of a $\pm 1$ variable with mean $t$ (the binary entropy of
$(1 + t) / 2$, with $0 \log 0 = 0$), $U m$ is the matrix-vector product and
$\langle \cdot, \cdot \rangle$ is the Euclidean inner product. The formula is evaluated at every
$m \in \mathbb{R}^d$, not only on the closed cube $[-1, 1]^d$.

Source: [S. Mei and Y. Wu, *Deep networks as denoising algorithms: sample-efficient learning of
diffusion models in high-dimensional graphical models*
(arXiv:2309.11420v1, §3, pp. 5 and 9)][mei2023denoising]: the free energy
$\mathcal{F}_t^{\mathrm{VI}}$ of Assumption 1 (p. 5) is $F$ with $U = A - K$ and
$h = \lambda_t \sigma_t^{-2} z$ (§3.3, p. 9). -/
noncomputable def freeEnergy {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (h m : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∑ i, spinEntropy (m i) - 1 / 2 * ⟪m, Matrix.toEuclideanCLM (𝕜 := ℝ) U m⟫ - ⟪h, m⟫

/-! ### The one-variable functions -/

private theorem hasDerivAt_artanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt artanh (1 - x ^ 2)⁻¹ x := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  have heq : (fun y => (log (1 + y) - log (1 - y)) / 2) =ᶠ[𝓝 x] artanh := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [artanh_eq_half_log (Ioo_subset_Icc_self hy),
      log_div (by linarith [hy.1]) (by linarith [hy.2])]
    ring
  have ha : HasDerivAt (fun y => log (1 + y)) (1 / (1 + x)) x := by
    simpa using ((hasDerivAt_id x).const_add 1).log h1.ne'
  have hb : HasDerivAt (fun y => log (1 - y)) (-1 / (1 - x)) x := by
    simpa using ((hasDerivAt_id x).const_sub 1).log h2.ne'
  refine (((ha.sub hb).div_const 2).congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring]
  field_simp
  ring

private theorem hasDerivAt_spinEntropy {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt spinEntropy (-artanh t) t := by
  have h1 : 0 < 1 + t := by linarith [ht.1]
  have h2 : 0 < 1 - t := by linarith [ht.2]
  have hp0 : (1 + t) / 2 ≠ 0 := by positivity
  have hp1 : (1 + t) / 2 ≠ 1 := by intro h; linarith [ht.2]
  have hlin : HasDerivAt (fun s : ℝ => (1 + s) / 2) (1 / 2) t := by
    simpa using ((hasDerivAt_id t).const_add 1).div_const 2
  refine ((hasDerivAt_binEntropy hp0 hp1).comp t hlin).congr_deriv ?_
  rw [artanh_eq_half_log (Ioo_subset_Icc_self ht),
    show 1 - (1 + t) / 2 = (1 - t) / 2 by ring, log_div h2.ne' two_ne_zero,
    log_div h1.ne' two_ne_zero, log_div h1.ne' h2.ne']
  ring

private theorem contDiffAt_spinEntropy {n : ℕ∞ω} {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ n spinEntropy t := by
  have h1 : (1 + t) / 2 ≠ 0 := by have := ht.1; intro h; linarith
  have h2 : 1 - (1 + t) / 2 ≠ 0 := by have := ht.2; intro h; linarith
  have hp : ContDiffAt ℝ n (fun s : ℝ => (1 + s) / 2) t := by fun_prop
  have e : spinEntropy = fun s => -((1 + s) / 2) * log ((1 + s) / 2) +
      -(1 - (1 + s) / 2) * log (1 - (1 + s) / 2) := by
    funext s
    rw [spinEntropy, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  rw [e]
  exact (hp.neg.mul (hp.log h1)).add
    ((contDiffAt_const.sub hp).neg.mul ((contDiffAt_const.sub hp).log h2))

/-- `-H(t) - t ^ 2 / 2` is convex on `(-1, 1)`: its derivative `artanh t - t` is monotone. -/
private theorem convexOn_neg_spinEntropy_sub_sq :
    ConvexOn ℝ (Ioo (-1 : ℝ) 1) (fun t => -spinEntropy t - t ^ 2 / 2) := by
  have hD : Convex ℝ (Ioo (-1 : ℝ) 1) := convex_Ioo _ _
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t => -spinEntropy t - t ^ 2 / 2) (artanh t - t) t := by
    intro t ht
    convert ((hasDerivAt_spinEntropy ht).neg).sub ((hasDerivAt_pow 2 t).div_const 2) using 1
    ring
  have hart : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t => artanh t - t) ((1 - t ^ 2)⁻¹ - 1) t :=
    fun t ht => (hasDerivAt_artanh ht).sub (hasDerivAt_id' t)
  have hmono : MonotoneOn (fun t => artanh t - t) (Ioo (-1 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg hD
      (fun t ht => (hart t ht).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]
      exact fun t ht => (hart t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro t ht
      rw [(hart t ht).deriv]
      have h0 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have : 1 ≤ (1 - t ^ 2)⁻¹ := (one_le_inv₀ h0).2 (by nlinarith)
      linarith
  refine MonotoneOn.convexOn_of_deriv hD
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioo]
    exact fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro x hx y hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    exact hmono hx hy hxy

/-- `-H` is `1`-strongly convex on `(-1, 1)`. -/
private theorem neg_spinEntropy_combo_le {x y s t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hy : y ∈ Ioo (-1 : ℝ) 1) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    -spinEntropy (s * x + t * y) ≤
      s * -spinEntropy x + t * -spinEntropy y - s * t / 2 * (x - y) ^ 2 := by
  have h := convexOn_neg_spinEntropy_sub_sq.2 hx hy hs ht hst
  simp only [smul_eq_mul] at h
  have e : (s * x + t * y) ^ 2 = s * x ^ 2 + t * y ^ 2 - s * t * (x - y) ^ 2 := by
    obtain rfl : t = 1 - s := by linarith
    ring
  nlinarith [h, e]

private theorem continuousOn_spinEntropy : ContinuousOn spinEntropy (Icc (-1) 1) := by
  unfold spinEntropy
  fun_prop

private theorem spinEntropy_one : spinEntropy 1 = 0 := by
  norm_num [spinEntropy]

private theorem spinEntropy_neg_one : spinEntropy (-1) = 0 := by
  norm_num [spinEntropy]

/-! ### The free energy -/

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem isOpen_openCube (d : ℕ) : IsOpen (openCube d) := by
  have : openCube d = ⋂ i, (fun m : EuclideanSpace ℝ (Fin d) => m i) ⁻¹' Ioo (-1) 1 := by
    ext m
    simp [openCube]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)

private theorem convex_openCube (d : ℕ) : Convex ℝ (openCube d) := by
  intro x hx y hy s t hs ht hst i
  simpa using convex_Ioo (-1 : ℝ) 1 (hx i) (hy i) hs ht hst

private theorem inner_apply_le_of_norm_le {T : E →L[ℝ] E} {a : ℝ} (hT : ‖T‖ ≤ a) (x : E) :
    ⟪x, T x⟫ ≤ a * ‖x‖ ^ 2 := by
  calc ⟪x, T x⟫ ≤ ‖x‖ * ‖T x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := by gcongr; exact T.le_opNorm x
    _ ≤ ‖x‖ * (a * ‖x‖) := by gcongr
    _ = a * ‖x‖ ^ 2 := by ring

private theorem inner_toEuclideanCLM_comm {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.IsSymm)
    (x y : E) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) U y⟫ = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) U x, y⟫ := by
  rw [real_inner_comm y (Matrix.toEuclideanCLM (𝕜 := ℝ) U x), Matrix.inner_toEuclideanCLM,
    Matrix.inner_toEuclideanCLM, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hU.eq,
    dotProduct_comm]

private theorem contDiffOn_freeEnergy (U : Matrix (Fin d) (Fin d) ℝ) (h : E) :
    ContDiffOn ℝ ∞ (freeEnergy U h) (openCube d) := by
  intro m hm
  refine ContDiffAt.contDiffWithinAt ?_
  have hproj : ∀ i, ContDiffAt ℝ ∞ (fun x : E => x i) m := fun i =>
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.contDiffAt
  have hsum : ContDiffAt ℝ ∞ (fun x : E => ∑ i, spinEntropy (x i)) m :=
    ContDiffAt.sum fun i _ => ContDiffAt.comp (g := spinEntropy) (f := fun x : E => x i) m
      (contDiffAt_spinEntropy (hm i)) (hproj i)
  have hquad : ContDiffAt ℝ ∞ (fun x : E => ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) U x⟫) m :=
    (contDiff_id.inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) U).contDiff).contDiffAt
  have hlin : ContDiffAt ℝ ∞ (fun x : E => ⟪h, x⟫) m :=
    (contDiff_const.inner ℝ contDiff_id).contDiffAt
  exact (hsum.neg.sub (contDiffAt_const.mul hquad)).sub hlin

private theorem hasGradientAt_freeEnergy {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.IsSymm) (h : E)
    {m : E} (hm : m ∈ openCube d) :
    HasGradientAt (freeEnergy U h)
      (WithLp.toLp 2 (fun i => artanh (m i)) - Matrix.toEuclideanCLM (𝕜 := ℝ) U m - h) m := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) U
  rw [hasGradientAt_iff_hasFDerivAt]
  have hA : HasFDerivAt (fun x : E => ∑ i, spinEntropy (x i))
      (∑ i, (-artanh (m i)) • (EuclideanSpace.proj i : E →L[ℝ] ℝ)) m := by
    have := HasFDerivAt.sum (u := Finset.univ)
      (A := fun i => spinEntropy ∘ (EuclideanSpace.proj i : E →L[ℝ] ℝ))
      (fun i _ => HasDerivAt.comp_hasFDerivAt (h₂ := spinEntropy) m
        (hasDerivAt_spinEntropy (hm i)) (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt)
    convert this using 1 <;> first | rfl | (ext x; simp)
  have hB : HasFDerivAt (fun x : E => ⟪x, T x⟫)
      ((fderivInnerCLM ℝ (m, T m)).comp ((ContinuousLinearMap.id ℝ E).prod T)) m :=
    (hasFDerivAt_id m).inner ℝ T.hasFDerivAt
  have hC : HasFDerivAt (fun x : E => ⟪h, x⟫) (innerSL ℝ h) m := (innerSL ℝ h).hasFDerivAt
  refine ((hA.neg.sub (hB.const_mul (1 / 2))).sub hC).congr_fderiv ?_
  ext v
  have e1 : ⟪m, T v⟫ = ⟪T m, v⟫ := inner_toEuclideanCLM_comm hU m v
  have e2 : ⟪v, T m⟫ = ⟪T m, v⟫ := real_inner_comm _ _
  have e3 : ⟪WithLp.toLp 2 (fun i => artanh (m i)), v⟫ = ∑ i, artanh (m i) * v i := by
    simp [PiLp.inner_apply, mul_comm]
  simp [fderivInnerCLM_apply, e1, e2, e3, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply]
  ring

private theorem hasFDerivAt_gradient_freeEnergy {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.IsSymm)
    (h : E) {m : E} (hm : m ∈ openCube d) :
    HasFDerivAt (gradient (freeEnergy U h))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (fun i => (1 - m i ^ 2)⁻¹) - U)) m := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) U
  have hev : gradient (freeEnergy U h) =ᶠ[𝓝 m]
      fun x => WithLp.toLp 2 (fun i => artanh (x i)) - T x - h := by
    filter_upwards [(isOpen_openCube d).mem_nhds hm] with x hx
    exact (hasGradientAt_freeEnergy hU h hx).gradient
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have hφ : HasFDerivAt (fun x : E => fun i => artanh (x i))
      (ContinuousLinearMap.pi fun i => (1 - m i ^ 2)⁻¹ • (EuclideanSpace.proj i : E →L[ℝ] ℝ))
      m :=
    hasFDerivAt_pi.2 fun i => HasDerivAt.comp_hasFDerivAt (h₂ := artanh) m
      (hasDerivAt_artanh (hm i)) (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt
  have hψ := ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ] E).hasFDerivAt.comp m hφ
  refine ((hψ.sub T.hasFDerivAt).sub_const h).congr_fderiv ?_
  ext v i
  simp [T, Matrix.mulVec_diagonal]

private theorem smul_one_le_diagonal_sub {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.IsSymm) {a : ℝ}
    (hUa : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) U‖ ≤ a) {m : E} (hm : m ∈ openCube d) :
    (1 - a) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
      Matrix.diagonal (fun i => (1 - m i ^ 2)⁻¹) - U := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact ((Matrix.isSymm_diagonal _).sub hU).sub (Matrix.isSymm_one.smul _)
  · have hq := inner_apply_le_of_norm_le hUa (WithLp.toLp 2 x)
    rw [Matrix.inner_toEuclideanCLM] at hq
    have hn : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i, x i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    rw [hn] at hq
    have hdiag : x ⬝ᵥ (Matrix.diagonal fun i => (1 - m i ^ 2)⁻¹).mulVec x =
        ∑ i, (1 - m i ^ 2)⁻¹ * x i ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hone : x ⬝ᵥ ((1 - a) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec x =
        (1 - a) * ∑ i, x i ^ 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      simp [dotProduct, sq]
    have hge : ∑ i, x i ^ 2 ≤ ∑ i, (1 - m i ^ 2)⁻¹ * x i ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := hm i
      have h0 : 0 < 1 - m i ^ 2 := by nlinarith [hi.1, hi.2]
      have h1 : 1 ≤ (1 - m i ^ 2)⁻¹ := (one_le_inv₀ h0).2 (by nlinarith)
      nlinarith [sq_nonneg (x i)]
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    rw [hdiag, hone]
    nlinarith [hq, hge]

private theorem strongConvexOn_freeEnergy {U : Matrix (Fin d) (Fin d) ℝ} {a : ℝ}
    (hUa : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) U‖ ≤ a) (h : E) :
    StrongConvexOn (openCube d) (1 - a) (freeEnergy U h) := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) U
  refine ⟨convex_openCube d, fun x hx y hy s t hs ht hst => ?_⟩
  have hterm : ∀ i, -spinEntropy ((s • x + t • y) i) ≤
      s * -spinEntropy (x i) + t * -spinEntropy (y i) - s * t / 2 * (x i - y i) ^ 2 := by
    intro i
    simpa using neg_spinEntropy_combo_le (hx i) (hy i) hs ht hst
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  simp only [Finset.sum_neg_distrib] at hsum
  have hn : ∑ i, (x i - y i) ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  rw [hn] at hsum
  have hQ : ⟪s • x + t • y, T (s • x + t • y)⟫ =
      s * ⟪x, T x⟫ + t * ⟪y, T y⟫ - s * t * ⟪x - y, T (x - y)⟫ := by
    obtain rfl : t = 1 - s := by linarith
    simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hlin : ⟪h, s • x + t • y⟫ = s * ⟪h, x⟫ + t * ⟪h, y⟫ := by
    simp only [inner_add_right, real_inner_smul_right]
  have key := mul_le_mul_of_nonneg_left (inner_apply_le_of_norm_le hUa (x - y))
    (mul_nonneg hs ht)
  simp only [freeEnergy, smul_eq_mul]
  rw [hQ, hlin]
  nlinarith [hsum, key]

/-- **Gradient, Hessian and critical point of the binary mean-field free energy.** Let
$d \ge 0$, let $U$ be a real symmetric $d \times d$ matrix whose operator norm for the
Euclidean norm on $\mathbb{R}^d$ satisfies $\|U\| \le a < 1$, and let $h \in \mathbb{R}^d$.
Write $H(t)$ for the entropy of a $\pm 1$ variable with mean $t$, the binary entropy of
$(1 + t) / 2$ (with $0 \log 0 = 0$), $F$ for the free energy
$F(m) = -\sum_i H(m_i) - \tfrac{1}{2} \langle m, U m \rangle - \langle h, m \rangle$ on
$\mathbb{R}^d$ and $C$ for the open cube $(-1, 1)^d$. Then:

* $H$ is continuous on $[-1, 1]$, and $H(1) = H(-1) = 0$.
* (a) $F$ is $C^\infty$ on $C$, and at every $m \in C$ it has the gradient
  $\nabla F(m) = \operatorname{artanh}(m) - U m - h$, with $\operatorname{artanh}$ applied
  coordinatewise.
* (b) At every $m \in C$ the gradient map $\nabla F$ is differentiable, and its
  derivative there, the Hessian of $F$, is the linear map of the matrix
  $\nabla^2 F(m) = \operatorname{diag}\bigl((1 - m_i^2)^{-1}\bigr) - U$; this matrix is at least
  $(1 - a) I$ in the Loewner order, that is, $\nabla^2 F(m) - (1 - a) I$ is positive
  semidefinite. Moreover $F$ is $(1 - a)$-strongly convex on $C$: $C$ is convex, and for
  $x, y \in C$ and $s, t \ge 0$ with $s + t = 1$,
  $F(s x + t y) \le s F(x) + t F(y) - s t \, \tfrac{1 - a}{2} \|x - y\|^2$.
* (c) There is $m^\star \in C$ such that: an $m \in C$ satisfies $\nabla F(m) = 0$ if and only
  if $m = m^\star$; an $m \in \mathbb{R}^d$ is a fixed point of the mean-field map
  $m \mapsto \tanh(U m + h)$, with $\tanh$ applied coordinatewise, if and only if $m = m^\star$;
  and an $m \in C$ minimizes $F$ over $C$ if and only if $m = m^\star$.

Nothing is stated about minimizers of $F$ over the closed cube $[-1, 1]^d$. The source works in
dimension $d \ge 1$; this theorem also covers $d = 0$, where $\mathbb{R}^0$ is a single point.

Source: [S. Mei and Y. Wu, *Deep networks as denoising algorithms: sample-efficient learning of
diffusion models in high-dimensional graphical models*
(arXiv:2309.11420v1, Appendix B.1, p. 29)][mei2023denoising], for the free energy of
Assumption 1 with $U = A - K$ and $h = \lambda_t \sigma_t^{-2} z$ (§3.3, p. 9): the gradient
(its formula there needs $A - K$ to be symmetric), the Hessian, its lower bound $(1 - a) I$
when $\|K - A\|_{\mathrm{op}} \le a < 1$, strong convexity, and the equivalence of the critical
equation with the fixed-point equation, which has a unique solution. The Hessian is displayed
there without the inverse on its diagonal term; Appendix C.1, p. 33, has the inverse, for the
free energy of a latent-variable Ising model. The source states the Hessian bound for every
$m \in [-1, 1]^d$ and obtains the fixed point from Brouwer's theorem. Derived here: the facts
about $H$, smoothness, the restriction to the open cube, uniqueness of the fixed point in all of
$\mathbb{R}^d$ (from Banach's fixed-point theorem, as the mean-field map is a contraction),
that $m^\star$ is the unique minimizer of $F$ over the open cube, and the case $d = 0$. -/
theorem freeEnergy_gradient_hessian_unique_critical_point
    (U : Matrix (Fin d) (Fin d) ℝ) (hU : U.IsSymm) {a : ℝ}
    (hUa : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) U‖ ≤ a) (ha : a < 1)
    (h : EuclideanSpace ℝ (Fin d)) :
    (ContinuousOn spinEntropy (Icc (-1) 1) ∧ spinEntropy 1 = 0 ∧ spinEntropy (-1) = 0) ∧
    (ContDiffOn ℝ ∞ (freeEnergy U h) (openCube d) ∧
      ∀ m ∈ openCube d, HasGradientAt (freeEnergy U h)
        (WithLp.toLp 2 (fun i => artanh (m i)) - Matrix.toEuclideanCLM (𝕜 := ℝ) U m - h) m) ∧
    ((∀ m ∈ openCube d,
        HasFDerivAt (gradient (freeEnergy U h))
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (fun i => (1 - m i ^ 2)⁻¹) - U)) m ∧
        (1 - a) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
          Matrix.diagonal (fun i => (1 - m i ^ 2)⁻¹) - U) ∧
      StrongConvexOn (openCube d) (1 - a) (freeEnergy U h)) ∧
    ∃ mstar ∈ openCube d,
      (∀ m ∈ openCube d, gradient (freeEnergy U h) m = 0 ↔ m = mstar) ∧
      (∀ m, Function.IsFixedPt (meanFieldMap (Matrix.toEuclideanCLM (𝕜 := ℝ) U) h) m ↔
        m = mstar) ∧
      ∀ m ∈ openCube d, IsMinOn (freeEnergy U h) (openCube d) m ↔ m = mstar := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans hUa
  have hgrad := fun m (hm : m ∈ openCube d) => hasGradientAt_freeEnergy hU h hm
  have hconv := strongConvexOn_freeEnergy hUa h
  refine ⟨⟨continuousOn_spinEntropy, spinEntropy_one, spinEntropy_neg_one⟩,
    ⟨contDiffOn_freeEnergy U h, hgrad⟩,
    ⟨fun m hm => ⟨hasFDerivAt_gradient_freeEnergy hU h hm, smul_one_le_diagonal_sub hU hUa hm⟩,
      hconv⟩, ?_⟩
  obtain ⟨mstar, hfix, huniq⟩ := existsUnique_meanFieldMap_eq_self
    (U := Matrix.toEuclideanCLM (𝕜 := ℝ) U) h (a := a.toNNReal) (Real.toNNReal_lt_one.2 ha)
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ha0, coe_nnNorm]; exact hUa)
  have hstar := (meanFieldMap_eq_self_iff _ h mstar).1 hfix
  have hcrit : ∀ m ∈ openCube d, gradient (freeEnergy U h) m = 0 ↔ m = mstar := by
    intro m hm
    rw [(hgrad m hm).gradient]
    constructor
    · intro h0
      refine huniq m ((meanFieldMap_eq_self_iff _ h m).2 ⟨hm, fun i => ?_⟩)
      have := congrArg (fun v : E => v i) h0
      simp at this ⊢
      linarith
    · intro hmeq
      rw [hmeq]
      ext i
      have hi := hstar.2 i
      simp at hi ⊢
      linarith
  refine ⟨mstar, hstar.1, hcrit, fun m => ⟨fun hm => huniq m hm, fun hm => hm ▸ hfix⟩, ?_⟩
  intro m hm
  constructor
  · intro hmin
    have h0 := (hmin.isLocalMin ((isOpen_openCube d).mem_nhds hm)).hasFDerivAt_eq_zero
      (hasGradientAt_iff_hasFDerivAt.1 (hgrad m hm))
    refine (hcrit m hm).1 ?_
    rw [(hgrad m hm).gradient]
    exact (InnerProductSpace.toDual ℝ E).injective (h0.trans (map_zero _).symm)
  · intro hmeq
    rw [hmeq] at hm ⊢
    have h0 : HasFDerivAt (freeEnergy U h) (0 : E →L[ℝ] ℝ) mstar := by
      have := hasGradientAt_iff_hasFDerivAt.1 (hgrad mstar hm)
      rwa [← (hgrad mstar hm).gradient, (hcrit mstar hm).2 rfl, map_zero] at this
    exact MathlibExt.Analysis.Convex.FirstOrderCondition.isMinOn_of_hasFDerivAt_eq_zero
      (UniformConvexOn.convexOn hconv fun r =>
        mul_nonneg (div_nonneg (sub_nonneg.2 ha.le) zero_le_two) (sq_nonneg r)) hm h0

end Cslib.MachineLearning.Variational.BinaryMeanField
