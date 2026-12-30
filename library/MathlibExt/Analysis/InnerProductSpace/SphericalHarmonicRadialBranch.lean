/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Analysis.InnerProductSpace.HarmonicProducts

/-!
# The decaying radial branch of a spherical harmonic

A spherical harmonic $Y$ of degree $\ell$ on the unit sphere in $\mathbb R^3$ is the restriction of
a harmonic homogeneous polynomial $H_\ell$ of degree $\ell$. This file shows that a harmonic field
$u(x) = R(r)Y(\omega)$ on $r = |x| > 0$, with $\omega = x/r$, that tends to zero at infinity has
radial factor $R(r) = R(1)\,r^{-\ell-1}$, writes it in Cartesian coordinates as
$H_\ell(x)/|x|^{2\ell+1}$, and gives the exterior basis in degree two.

## Main statements

* `MathlibExt.Analysis.InnerProductSpace.exterior_radial_branch_sphericalHarmonic`: the decaying
  radial factor, the Cartesian form of the field, and the degree-two exterior basis.

## Implementation notes

A spherical harmonic is given by its polynomial $H_\ell$, a real polynomial in three variables
evaluated at the coordinates of a point of `EuclideanSpace ℝ (Fin 3)`; it is harmonic when the
Laplacian `Δ` of its polynomial function vanishes everywhere, and $Y$ is nonzero when $H_\ell$ does
not vanish at some unit vector. A field is harmonic on $r > 0$ in the sense of
`InnerProductSpace.HarmonicOnNhd` on the complement of the origin, no regularity of $R$ is
assumed, and tending to zero at infinity is a limit along `Filter.cocompact`.

The proof writes $u(x) = G(|x|^2)H_\ell(x)$ with $G(s) = s^{-\ell/2}R(\sqrt s)$, which is $C^2$
on $s > 0$ because $u$ is, along a ray where $Y \ne 0$. The product rule
`HarmonicProducts.laplacian_mul`, the Laplacian of a function of $|x|^2$ and Euler's identity
$x \cdot \nabla H_\ell = \ell H_\ell$ give
$\Delta u = H_\ell\,\bigl(4sG''(s) + (4\ell+6)G'(s)\bigr)$ at $s = |x|^2$. Hence
$s^{\ell+3/2}G'(s)$ is constant on $s > 0$, so $R(r) = Ar^\ell + Br^{-\ell-1}$, and decay along
the ray forces $A = 0$. In degree two, the Laplacian of a homogeneous quadratic is twice the sum of
its square coefficients, which gives the basis.

## References

* [Victor Ivrii, *Partial Differential Equations* (§8.1.2, p. 272, Table 8.2; equations
  8.1.1–8.1.4, p. 269; Table 8.1, p. 270) (not read; unverified)][ivrii2021pde]
-/

public section

open InnerProductSpace Laplacian Filter Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem laplacian_comp_normSq {G : ℝ → ℝ} {x : E} (hG : ContDiffAt ℝ 2 G (‖x‖ ^ 2)) :
    Δ (fun y : E => G (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * deriv (deriv G) (‖x‖ ^ 2) + 2 * Module.finrank ℝ E * deriv G (‖x‖ ^ 2) := by
  set b := stdOrthonormalBasis ℝ E
  set f : E → ℝ := fun y => G (‖y‖ ^ 2) with hfdef
  have hq : ∀ y : E, HasFDerivAt (fun y : E => ‖y‖ ^ 2) (2 • innerSL ℝ y) y :=
    fun y => (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hqc : Continuous fun y : E => ‖y‖ ^ 2 := by fun_prop
  have hqs : ContDiff ℝ 2 fun y : E => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  have hfC : ContDiffAt ℝ 2 f x := hG.comp x hqs.contDiffAt
  have hGev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G (‖y‖ ^ 2) := by
    have h1 : ∀ᶠ s in 𝓝 (‖x‖ ^ 2), DifferentiableAt ℝ G s :=
      (hG.eventually (by simp)).mono fun s hs => hs.differentiableAt (by norm_num)
    exact hqc.continuousAt.eventually h1
  have hfd : ∀ v : E, (fun y => fderiv ℝ f y v) =ᶠ[𝓝 x]
      fun y => deriv G (‖y‖ ^ 2) * (2 * inner ℝ v y) := by
    intro v
    filter_upwards [hGev] with y hy
    have := ((hy.hasDerivAt).comp_hasFDerivAt y (hq y)).fderiv
    simp only [hfdef] at this ⊢
    rw [show (fun y : E => G (‖y‖ ^ 2)) = G ∘ fun y : E => ‖y‖ ^ 2 from rfl, this]
    simp [innerSL_apply_apply, real_inner_comm]
  have hdG : DifferentiableAt ℝ (deriv G) (‖x‖ ^ 2) :=
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hc : HasFDerivAt (fun y : E => deriv G (‖y‖ ^ 2))
      (deriv (deriv G) (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := deriv G) (f := fun y : E => ‖y‖ ^ 2) x hdG.hasDerivAt (hq x)
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hfC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hlap : Δ f x = ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (b i)) x (b i) := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f b) x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply hDf (differentiableAt_const _)]
    simp
  have hterm : ∀ v : E, fderiv ℝ (fun y => fderiv ℝ f y v) x v =
      deriv G (‖x‖ ^ 2) * (2 * inner ℝ v v) +
        2 * inner ℝ v x * (deriv (deriv G) (‖x‖ ^ 2) * (2 * inner ℝ x v)) := by
    intro v
    rw [(hfd v).fderiv_eq]
    have hl : HasFDerivAt (fun y : E => 2 * inner ℝ v y) ((2 : ℝ) • innerSL ℝ v) x := by
      have := ((innerSL ℝ v).hasFDerivAt (x := x)).const_mul (2 : ℝ)
      simpa [innerSL_apply_apply] using this
    rw [(hc.fun_mul hl).fderiv]
    simp [innerSL_apply_apply, smul_eq_mul]
  rw [hlap]
  simp only [hterm]
  have hsum1 : ∑ i, inner ℝ (b i) (b i) = (Module.finrank ℝ E : ℝ) := by
    simp [b.orthonormal.1]
  have hsum2 : ∑ i, inner ℝ (b i) x * inner ℝ x (b i) = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (b i) x, real_inner_comm x (b i)]
  have : ∀ i, deriv G (‖x‖ ^ 2) * (2 * inner ℝ (b i) (b i)) +
      2 * inner ℝ (b i) x * (deriv (deriv G) (‖x‖ ^ 2) * (2 * inner ℝ x (b i))) =
      2 * deriv G (‖x‖ ^ 2) * inner ℝ (b i) (b i) +
        4 * deriv (deriv G) (‖x‖ ^ 2) * (inner ℝ (b i) x * inner ℝ x (b i)) := fun i => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1, hsum2]
  ring

private theorem fderiv_evalE_self {ℓ : ℕ} {H : MvPolynomial (Fin 3) ℝ} (hH : H.IsHomogeneous ℓ)
    (x : E3) :
    fderiv ℝ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) H) x x =
      ℓ * MvPolynomial.eval (WithLp.ofLp x) H := by
  set P : E3 → ℝ := fun y => MvPolynomial.eval (WithLp.ofLp y) H with hP
  have hdiff : Differentiable ℝ P :=
    (((AnalyticOnNhd.eval_mvPolynomial H).contDiff (n := 1)).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).contDiff).differentiable (by norm_num)
  have hray : ∀ t : ℝ, P (t • x) = t ^ ℓ * P x := fun t => by
    simp only [hP, WithLp.ofLp_smul]
    exact hH.eval_smul t _
  have h1 : HasDerivAt (fun t : ℝ => P (t • x)) (fderiv ℝ P x x) 1 := by
    have hl : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have := (hdiff (1 • x)).hasFDerivAt.comp_hasDerivAt (1 : ℝ) hl
    rw [one_smul] at this
    exact this
  have h2 : HasDerivAt (fun t : ℝ => P (t • x)) ((ℓ : ℝ) * P x) 1 := by
    have : HasDerivAt (fun t : ℝ => t ^ ℓ * P x) ((ℓ : ℝ) * 1 ^ (ℓ - 1) * P x) 1 :=
      (hasDerivAt_pow ℓ (1 : ℝ)).mul_const _
    simp only [one_pow, mul_one] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun t => hray t)
  exact h1.unique h2

private theorem laplacian_radial_mul_evalE {ℓ : ℕ} {H : MvPolynomial (Fin 3) ℝ}
    (hH : H.IsHomogeneous ℓ)
    {G : ℝ → ℝ} {x : E3} (hG : ContDiffAt ℝ 2 G (‖x‖ ^ 2))
    (hharm : Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) H) x = 0) :
    Δ (fun y : E3 => G (‖y‖ ^ 2) * MvPolynomial.eval (WithLp.ofLp y) H) x =
      MvPolynomial.eval (WithLp.ofLp x) H *
        (4 * ‖x‖ ^ 2 * deriv (deriv G) (‖x‖ ^ 2) + (4 * ℓ + 6) * deriv G (‖x‖ ^ 2)) := by
  set P : E3 → ℝ := fun y => MvPolynomial.eval (WithLp.ofLp y) H with hP
  have hqs : ContDiff ℝ 2 fun y : E3 => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  have hfC : ContDiffAt ℝ 2 (fun y : E3 => G (‖y‖ ^ 2)) x := hG.comp x hqs.contDiffAt
  have hPC : ContDiffAt ℝ 2 P x :=
    ((AnalyticOnNhd.eval_mvPolynomial H).contDiff.comp
      (EuclideanSpace.equiv (Fin 3) ℝ).contDiff).contDiffAt
  rw [HarmonicProducts.laplacian_mul hfC hPC, hharm, laplacian_comp_normSq hG,
    finrank_euclideanSpace_fin]
  have hGd : DifferentiableAt ℝ G (‖x‖ ^ 2) := hG.differentiableAt (by norm_num)
  have hfd : fderiv ℝ (fun y : E3 => G (‖y‖ ^ 2)) x (gradient P x) =
      deriv G (‖x‖ ^ 2) * (2 * inner ℝ (gradient P x) x) := by
    have := (HasDerivAt.comp_hasFDerivAt (h₂ := G) (f := fun y : E3 => ‖y‖ ^ 2) x hGd.hasDerivAt
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).fderiv
    rw [show (fun y : E3 => G (‖y‖ ^ 2)) = G ∘ fun y : E3 => ‖y‖ ^ 2 from rfl, this]
    simp [innerSL_apply_apply]
  have hinner : inner ℝ (gradient (fun y : E3 => G (‖y‖ ^ 2)) x) (gradient P x) =
      deriv G (‖x‖ ^ 2) * (2 * (ℓ * P x)) := by
    rw [inner_gradient_left, hfd, inner_gradient_left, fderiv_evalE_self hH x]
  rw [hinner]
  push_cast
  ring

private theorem radial_factor_eq {ℓ : ℕ} {H : MvPolynomial (Fin 3) ℝ} (hH : H.IsHomogeneous ℓ)
    (hharm : ∀ x : E3, Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) H) x = 0)
    (hY : ∃ ω : E3, ‖ω‖ = 1 ∧ MvPolynomial.eval (WithLp.ofLp ω) H ≠ 0) (R : ℝ → ℝ)
    (hu : HarmonicOnNhd
      (fun x : E3 => R ‖x‖ * MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x)) H) {x | x ≠ 0})
    (hdec : Tendsto (fun x : E3 => R ‖x‖ * MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x)) H)
      (cocompact E3) (𝓝 0)) :
    ∀ r : ℝ, 0 < r → R r = R 1 * r ^ (-(ℓ : ℤ) - 1) := by
  obtain ⟨ω, hω1, hPω⟩ := hY
  set P : E3 → ℝ := fun y => MvPolynomial.eval (WithLp.ofLp y) H with hP
  set u : E3 → ℝ := fun x => R ‖x‖ * P (‖x‖⁻¹ • x) with hudef
  have hPsmul : ∀ (c : ℝ) (y : E3), P (c • y) = c ^ ℓ * P y := fun c y => by
    simp only [hP, WithLp.ofLp_smul]
    exact hH.eval_smul c _
  have hPω' : P ω ≠ 0 := hPω
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω1
  have hray : ∀ t : ℝ, 0 < t → u (t • ω) = R t * P ω := by
    intro t ht
    have hn : ‖t • ω‖ = t := by rw [norm_smul, hω1, Real.norm_of_nonneg ht.le, mul_one]
    simp only [hudef, hn, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  set G : ℝ → ℝ := fun s => R (Real.sqrt s) / Real.sqrt s ^ ℓ with hGdef
  have hu_eq : ∀ x : E3, x ≠ 0 → u x = G (‖x‖ ^ 2) * P x := by
    intro x hx
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [hudef, hGdef, Real.sqrt_sq hn.le, hPsmul, inv_pow]
    field_simp
  have hG_ray : ∀ s : ℝ, 0 < s → G s = u (Real.sqrt s • ω) / (P ω * Real.sqrt s ^ ℓ) := by
    intro s hs
    have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    rw [hray _ hsq]
    simp only [hGdef]
    field_simp [hPω']
  have hGC : ∀ s : ℝ, 0 < s → ContDiffAt ℝ 2 G s := by
    intro s hs
    have hsq0 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hsq : ContDiffAt ℝ 2 (fun s : ℝ => Real.sqrt s) s := Real.contDiffAt_sqrt hs.ne'
    have hpt : Real.sqrt s • ω ≠ 0 := smul_ne_zero hsq0.ne' hω0
    have huC : ContDiffAt ℝ 2 u (Real.sqrt s • ω) := (hu _ hpt).1
    have hline : ContDiffAt ℝ 2 (fun t : ℝ => Real.sqrt t • ω) s :=
      hsq.smul (contDiffAt_const (c := ω))
    have hcomp : ContDiffAt ℝ 2 (fun s : ℝ => u (Real.sqrt s • ω)) s :=
      ContDiffAt.comp (g := u) (f := fun t : ℝ => Real.sqrt t • ω) s huC hline
    have hden : ContDiffAt ℝ 2 (fun s : ℝ => P ω * Real.sqrt s ^ ℓ) s :=
      contDiffAt_const.mul (hsq.pow ℓ)
    have hne : P ω * Real.sqrt s ^ ℓ ≠ 0 := mul_ne_zero hPω' (pow_ne_zero _ hsq0.ne')
    refine (hcomp.div hden hne).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact hG_ray t ht
  have hode : ∀ s : ℝ, 0 < s → 4 * s * deriv (deriv G) s + (4 * ℓ + 6) * deriv G s = 0 := by
    intro s hs
    have hsq0 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    set x : E3 := Real.sqrt s • ω with hxdef
    have hx : x ≠ 0 := smul_ne_zero hsq0.ne' hω0
    have hxs : ‖x‖ ^ 2 = s := by
      rw [hxdef, norm_smul, hω1, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hs.le]
    have hev : u =ᶠ[𝓝 x] fun y => G (‖y‖ ^ 2) * P y := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy using hu_eq y hy
    have h0 : Δ u x = 0 := (hu x hx).2.self_of_nhds
    have hGx : ContDiffAt ℝ 2 G (‖x‖ ^ 2) := by rw [hxs]; exact hGC s hs
    rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_radial_mul_evalE hH hGx (hharm x),
      hxs] at h0
    have hPx : P x ≠ 0 := by
      rw [hxdef, hPsmul]; exact mul_ne_zero (pow_ne_zero _ hsq0.ne') hPω'
    exact (mul_eq_zero.mp h0).resolve_left hPx
  -- solve the ODE on `(0, ∞)`: first `s ^ (ℓ + 3/2) * G' s` is constant
  have hdGd : ∀ s : ℝ, 0 < s → DifferentiableAt ℝ (deriv G) s := fun s hs =>
    (((hGC s hs).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hGd : ∀ s : ℝ, 0 < s → DifferentiableAt ℝ G s :=
    fun s hs => (hGC s hs).differentiableAt (by norm_num)
  have hφd : ∀ s : ℝ, 0 < s → HasDerivAt (fun s : ℝ => s ^ ((ℓ : ℝ) + 3 / 2) * deriv G s)
      (((ℓ : ℝ) + 3 / 2) * s ^ ((ℓ : ℝ) + 3 / 2 - 1) * deriv G s +
        s ^ ((ℓ : ℝ) + 3 / 2) * deriv (deriv G) s) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => s ^ ((ℓ : ℝ) + 3 / 2))
        (((ℓ : ℝ) + 3 / 2) * s ^ ((ℓ : ℝ) + 3 / 2 - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    exact h1.mul (hdGd s hs).hasDerivAt
  have hφconst : ∀ s : ℝ, 0 < s →
      s ^ ((ℓ : ℝ) + 3 / 2) * deriv G s = (1 : ℝ) ^ ((ℓ : ℝ) + 3 / 2) * deriv G 1 := by
    intro s hs
    refine IsOpen.is_const_of_deriv_eq_zero (f := fun s : ℝ => s ^ ((ℓ : ℝ) + 3 / 2) * deriv G s)
      (s := Set.Ioi (0 : ℝ)) isOpen_Ioi isPreconnected_Ioi
      (fun t ht => (hφd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_) hs (show (0 : ℝ) < 1 by norm_num)
    rw [(hφd t ht).deriv, Pi.zero_apply]
    have h := hode t ht
    have hsa : t ^ ((ℓ : ℝ) + 3 / 2) = t * t ^ ((ℓ : ℝ) + 3 / 2 - 1) := by
      have h0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
      rw [← Real.rpow_one_add' ht.le (by intro h; linarith)]
      congr 1
      ring
    rw [hsa]
    linear_combination (t ^ ((ℓ : ℝ) + 3 / 2 - 1) / 4) * h
  set K : ℝ := deriv G 1 with hK
  have hG' : ∀ s : ℝ, 0 < s → deriv G s = K * s ^ (-((ℓ : ℝ) + 3 / 2)) := by
    intro s hs
    have h := hφconst s hs
    rw [Real.one_rpow, one_mul] at h
    have hpos : 0 < s ^ ((ℓ : ℝ) + 3 / 2) := Real.rpow_pos_of_pos hs _
    rw [Real.rpow_neg hs.le, ← h]
    field_simp
  -- then `G s + K / (ℓ + 1/2) * s ^ (-(ℓ + 1/2))` is constant
  have hc0 : ((ℓ : ℝ) + 1 / 2) ≠ 0 := by positivity
  have hψd : ∀ s : ℝ, 0 < s → HasDerivAt
      (fun s : ℝ => G s + K / ((ℓ : ℝ) + 1 / 2) * s ^ (-((ℓ : ℝ) + 1 / 2)))
      (deriv G s + K / ((ℓ : ℝ) + 1 / 2) *
        (-((ℓ : ℝ) + 1 / 2) * s ^ (-((ℓ : ℝ) + 1 / 2) - 1))) s := by
    intro s hs
    exact (hGd s hs).hasDerivAt.add
      ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul _)
  have hψconst : ∀ s : ℝ, 0 < s →
      G s + K / ((ℓ : ℝ) + 1 / 2) * s ^ (-((ℓ : ℝ) + 1 / 2)) =
        G 1 + K / ((ℓ : ℝ) + 1 / 2) * (1 : ℝ) ^ (-((ℓ : ℝ) + 1 / 2)) := by
    intro s hs
    refine IsOpen.is_const_of_deriv_eq_zero
      (f := fun s : ℝ => G s + K / ((ℓ : ℝ) + 1 / 2) * s ^ (-((ℓ : ℝ) + 1 / 2)))
      (s := Set.Ioi (0 : ℝ)) isOpen_Ioi isPreconnected_Ioi
      (fun t ht => (hψd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_) hs (show (0 : ℝ) < 1 by norm_num)
    rw [(hψd t ht).deriv, Pi.zero_apply, hG' t ht]
    have : -((ℓ : ℝ) + 1 / 2) - 1 = -((ℓ : ℝ) + 3 / 2) := by ring
    rw [this]
    field_simp
    ring
  set A : ℝ := G 1 + K / ((ℓ : ℝ) + 1 / 2) * (1 : ℝ) ^ (-((ℓ : ℝ) + 1 / 2)) with hA
  set c : ℝ := K / ((ℓ : ℝ) + 1 / 2) with hc
  -- the radial factor on `(0, ∞)`
  have hR : ∀ r : ℝ, 0 < r → R r = A * r ^ ℓ - c * r ^ (-(ℓ : ℝ) - 1) := by
    intro r hr
    have hGr : G (r ^ 2) = R r / r ^ ℓ := by simp only [hGdef, Real.sqrt_sq hr.le]
    have h := hψconst (r ^ 2) (by positivity)
    rw [hGr] at h
    have hpow : (r ^ 2) ^ (-((ℓ : ℝ) + 1 / 2)) * r ^ ℓ = r ^ (-(ℓ : ℝ) - 1) := by
      rw [← Real.rpow_natCast_mul hr.le, ← Real.rpow_natCast, ← Real.rpow_add hr]
      congr 1
      push_cast
      ring
    have hrl : r ^ ℓ ≠ 0 := pow_ne_zero _ hr.ne'
    have : R r = (A - c * (r ^ 2) ^ (-((ℓ : ℝ) + 1 / 2))) * r ^ ℓ := by
      rw [← h]; field_simp; ring
    rw [this, sub_mul, mul_assoc, hpow]
  -- decay at infinity forces `A = 0`
  have htend : Tendsto (fun t : ℝ => t • ω) atTop (cocompact E3) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
    have : (fun t : ℝ => dist (t • ω) 0) = fun t => |t| := by
      funext t; rw [dist_zero_right, norm_smul, hω1, mul_one, Real.norm_eq_abs]
    rw [this]
    exact tendsto_abs_atTop_atTop
  have hlimR : Tendsto R atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => R t * P ω) atTop (𝓝 0) := by
      refine (hdec.comp htend).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact hray t ht
    have h2 := h1.div_const (P ω)
    rw [zero_div] at h2
    refine h2.congr' ?_
    filter_upwards with t
    exact mul_div_cancel_right₀ _ hPω'
  have hlimA : Tendsto (fun t : ℝ => A * t ^ ℓ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => c * t ^ (-(ℓ : ℝ) - 1)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := (ℓ : ℝ) + 1) (by positivity)).const_mul c
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards with t
      congr 2
      ring
    have h2 := hlimR.add h1
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [hR t ht]
    ring
  have hA0 : A = 0 := by
    have h1 : Tendsto (fun t : ℝ => |A * t ^ ℓ|) atTop (𝓝 0) := by
      simpa using hlimA.abs
    have h2 : |A| ≤ 0 := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      rw [abs_mul]
      have : 1 ≤ |t ^ ℓ| := by
        rw [abs_of_nonneg (by positivity)]
        exact one_le_pow₀ ht
      nlinarith [abs_nonneg A]
    exact abs_nonpos_iff.mp h2
  intro r hr
  have h1 := hR 1 one_pos
  rw [hA0, Real.one_rpow, one_pow] at h1
  rw [hR r hr, hA0, h1]
  have : (r : ℝ) ^ (-(ℓ : ℝ) - 1) = r ^ (-(ℓ : ℤ) - 1) := by
    rw [← Real.rpow_intCast]
    push_cast
    ring_nf
  rw [this]
  ring

private theorem cartesian_identity {ℓ : ℕ} {H : MvPolynomial (Fin 3) ℝ} (hH : H.IsHomogeneous ℓ)
    {x : E3} (hx : x ≠ 0) :
    MvPolynomial.eval (WithLp.ofLp x) H =
        ‖x‖ ^ ℓ * MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x)) H ∧
      ‖x‖ ^ (-(ℓ : ℤ) - 1) * MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x)) H =
        MvPolynomial.eval (WithLp.ofLp x) H / ‖x‖ ^ (2 * ℓ + 1) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs : MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x)) H =
      (‖x‖⁻¹) ^ ℓ * MvPolynomial.eval (WithLp.ofLp x) H := by
    rw [WithLp.ofLp_smul]; exact hH.eval_smul _ _
  refine ⟨?_, ?_⟩
  · rw [hs, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul]
  · rw [hs, inv_pow, zpow_sub₀ hn.ne', zpow_neg, zpow_natCast, zpow_one]
    field_simp
    ring

private theorem laplacian_coord (i : Fin 3) (x : E3) :
    Δ (fun y : E3 => (WithLp.ofLp y) i) x = 0 := by
  set b := stdOrthonormalBasis ℝ E3
  have hl : (fun y : E3 => (WithLp.ofLp y) i) = fun y => EuclideanSpace.proj i y := rfl
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) x]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [iteratedFDeriv_two_apply, hl]
  have : (fderiv ℝ fun y : E3 => EuclideanSpace.proj i y) = fun _ => EuclideanSpace.proj i :=
    funext fun y => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).fderiv
  rw [this]
  simp

private theorem laplacian_coord_mul (i j : Fin 3) (x : E3) :
    Δ (fun y : E3 => (WithLp.ofLp y) i * (WithLp.ofLp y) j) x = if i = j then 2 else 0 := by
  have hc : ∀ k : Fin 3, ContDiff ℝ 2 fun y : E3 => (WithLp.ofLp y) k := fun k =>
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff
  rw [HarmonicProducts.laplacian_mul (hc i).contDiffAt (hc j).contDiffAt, laplacian_coord,
    laplacian_coord]
  have hfd : ∀ (k : Fin 3) (v : E3), fderiv ℝ (fun y : E3 => (WithLp.ofLp y) k) x v = v k :=
    fun k v => by
      rw [show (fun y : E3 => (WithLp.ofLp y) k) = fun y => EuclideanSpace.proj k y from rfl,
        (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).fderiv]
      rfl
  have hinner : inner ℝ (gradient (fun y : E3 => (WithLp.ofLp y) i) x)
      (gradient (fun y : E3 => (WithLp.ofLp y) j) x) = if i = j then 1 else 0 := by
    rw [inner_gradient_left, hfd]
    have h2 : (gradient (fun y : E3 => (WithLp.ofLp y) j) x) i =
        fderiv ℝ (fun y : E3 => (WithLp.ofLp y) j) x (EuclideanSpace.single i 1) := by
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
      simp
    rw [h2, hfd]
    simp [PiLp.single_apply, eq_comm]
  rw [hinner]
  split_ifs <;> ring

/-- The coefficient expansion of a homogeneous quadratic in three variables. -/
private theorem eq_of_isHomogeneous_two {N : MvPolynomial (Fin 3) ℝ} (hN : N.IsHomogeneous 2) :
    N = MvPolynomial.C (N.coeff (Finsupp.single 0 2)) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (N.coeff (Finsupp.single 1 2)) * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (N.coeff (Finsupp.single 2 2)) * MvPolynomial.X 2 ^ 2 +
      MvPolynomial.C (N.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) *
        (MvPolynomial.X 0 * MvPolynomial.X 1) +
      MvPolynomial.C (N.coeff (Finsupp.single 0 1 + Finsupp.single 2 1)) *
        (MvPolynomial.X 0 * MvPolynomial.X 2) +
      MvPolynomial.C (N.coeff (Finsupp.single 1 1 + Finsupp.single 2 1)) *
        (MvPolynomial.X 1 * MvPolynomial.X 2) := by
  have hdeg : ∀ d : Fin 3 →₀ ℕ, N.coeff d ≠ 0 → d 0 + d 1 + d 2 = 2 := fun d h => by
    have := hN h
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  have hadd : ∀ (p q : MvPolynomial (Fin 3) ℝ) (d : Fin 3 →₀ ℕ),
      (p + q).coeff d = p.coeff d + q.coeff d := fun p q d => by simp
  ext m
  simp only [MvPolynomial.X_pow_eq_monomial]
  simp only [hadd, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    mul_one, MvPolynomial.coeff_monomial]
  by_cases hm : m 0 + m 1 + m 2 = 2
  · have hcases : (m 0 = 2 ∧ m 1 = 0 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 2 ∧ m 2 = 0) ∨
        (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 2) ∨ (m 0 = 1 ∧ m 1 = 1 ∧ m 2 = 0) ∨
        (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 1) ∨ (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 1) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · obtain rfl : m = Finsupp.single 0 2 :=
        Finsupp.ext fun i => by fin_cases i <;> simp [h0, h1, h2]
      simp [Finsupp.ext_iff, Fin.forall_fin_succ]
    · obtain rfl : m = Finsupp.single 1 2 :=
        Finsupp.ext fun i => by fin_cases i <;> simp [h0, h1, h2]
      simp [Finsupp.ext_iff, Fin.forall_fin_succ]
    · obtain rfl : m = Finsupp.single 2 2 :=
        Finsupp.ext fun i => by fin_cases i <;> simp [h0, h1, h2]
      simp [Finsupp.ext_iff, Fin.forall_fin_succ]
    · obtain rfl : m = Finsupp.single 0 1 + Finsupp.single 1 1 :=
        Finsupp.ext fun i => by fin_cases i <;> simp [h0, h1, h2]
      simp [Finsupp.ext_iff, Fin.forall_fin_succ]
    · obtain rfl : m = Finsupp.single 0 1 + Finsupp.single 2 1 :=
        Finsupp.ext fun i => by fin_cases i <;> simp [h0, h1, h2]
      simp [Finsupp.ext_iff, Fin.forall_fin_succ]
    · obtain rfl : m = Finsupp.single 1 1 + Finsupp.single 2 1 :=
        Finsupp.ext fun i => by fin_cases i <;> simp [h0, h1, h2]
      simp [Finsupp.ext_iff, Fin.forall_fin_succ]
  · have hz : N.coeff m = 0 := by
      by_contra h; exact hm (hdeg m h)
    rw [hz]
    have n1 : Finsupp.single (0 : Fin 3) 2 ≠ m := fun h => hm (by rw [← h]; simp)
    have n2 : Finsupp.single (1 : Fin 3) 2 ≠ m := fun h => hm (by rw [← h]; simp)
    have n3 : Finsupp.single (2 : Fin 3) 2 ≠ m := fun h => hm (by rw [← h]; simp)
    have n4 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 ≠ m := fun h =>
      hm (by rw [← h]; simp)
    have n5 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 ≠ m := fun h =>
      hm (by rw [← h]; simp)
    have n6 : Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1 ≠ m := fun h =>
      hm (by rw [← h]; simp)
    simp only [n1, n2, n3, n4, n5, n6, ite_false, mul_zero, add_zero]

private theorem laplacian_evalE_X_mul_X (i j : Fin 3) (x : E3) :
    Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) (MvPolynomial.X i * MvPolynomial.X j)) x =
      if i = j then 2 else 0 := by
  simpa [MvPolynomial.eval_X] using laplacian_coord_mul i j x

private theorem laplacian_evalE_X_sq (i : Fin 3) (x : E3) :
    Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) (MvPolynomial.X i ^ 2)) x = 2 := by
  rw [pow_two, laplacian_evalE_X_mul_X]; simp

private theorem laplacian_evalE_quadratic {N : MvPolynomial (Fin 3) ℝ} (hN : N.IsHomogeneous 2)
    (x : E3) :
    Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) N) x =
      2 * (N.coeff (Finsupp.single 0 2) + N.coeff (Finsupp.single 1 2) +
        N.coeff (Finsupp.single 2 2)) := by
  have hC : ∀ p : MvPolynomial (Fin 3) ℝ,
      ContDiffAt ℝ 2 (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) p) x := fun p =>
    ((AnalyticOnNhd.eval_mvPolynomial p).contDiff.comp
      (EuclideanSpace.equiv (Fin 3) ℝ).contDiff).contDiffAt
  have hadd : ∀ p q : MvPolynomial (Fin 3) ℝ,
      Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) (p + q)) x =
        Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) p) x +
          Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) q) x := fun p q => by
    simp only [map_add]
    exact (hC p).laplacian_add (hC q)
  have hCmul : ∀ (c : ℝ) (p : MvPolynomial (Fin 3) ℝ),
      Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) (MvPolynomial.C c * p)) x =
        c * Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) p) x := fun c p => by
    have h := laplacian_smul c (hC p)
    simp only [map_mul, MvPolynomial.eval_C]
    simp only [smul_eq_mul] at h
    exact h
  have hexp := eq_of_isHomogeneous_two hN
  conv_lhs => rw [hexp]
  simp only [hadd, hCmul, laplacian_evalE_X_sq, laplacian_evalE_X_mul_X]
  simp
  ring

/-- The five numerators of the degree-two exterior basis. -/
private noncomputable def degTwo : Fin 5 → MvPolynomial (Fin 3) ℝ :=
  ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 2,
    MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2,
    MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2 ^ 2]

private theorem degTwo_isHomogeneous (i : Fin 5) : (degTwo i).IsHomogeneous 2 := by
  have hXX : ∀ a b : Fin 3, (MvPolynomial.X a * MvPolynomial.X b :
      MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := fun a b =>
    (MvPolynomial.isHomogeneous_X ℝ a).mul (MvPolynomial.isHomogeneous_X ℝ b)
  have hsq : ∀ a : Fin 3, (MvPolynomial.X a ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 :=
    fun a => MvPolynomial.isHomogeneous_X_pow a 2
  fin_cases i
  · exact hXX 0 1
  · exact hXX 0 2
  · exact hXX 1 2
  · exact (hsq 0).sub (hsq 1)
  · exact (hsq 0).sub (hsq 2)

private theorem degTwo_harmonic (i : Fin 5) (x : E3) :
    Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) (degTwo i)) x = 0 := by
  have hC : ∀ p : MvPolynomial (Fin 3) ℝ,
      ContDiffAt ℝ 2 (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) p) x := fun p =>
    ((AnalyticOnNhd.eval_mvPolynomial p).contDiff.comp
      (EuclideanSpace.equiv (Fin 3) ℝ).contDiff).contDiffAt
  fin_cases i
  · change Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y)
      (MvPolynomial.X 0 * MvPolynomial.X 1)) x = 0
    rw [laplacian_evalE_X_mul_X]; simp
  · change Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y)
      (MvPolynomial.X 0 * MvPolynomial.X 2)) x = 0
    rw [laplacian_evalE_X_mul_X]; simp
  · change Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y)
      (MvPolynomial.X 1 * MvPolynomial.X 2)) x = 0
    rw [laplacian_evalE_X_mul_X]; simp
  · change Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y)
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2)) x = 0
    have h : Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y)
        (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2)) x =
        Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) (MvPolynomial.X 0 ^ 2)) x -
          Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) (MvPolynomial.X 1 ^ 2)) x := by
      simp only [map_sub]
      exact (hC _).laplacian_sub (hC _)
    rw [h, laplacian_evalE_X_sq, laplacian_evalE_X_sq, sub_self]
  · change Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y)
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2 ^ 2)) x = 0
    have h : Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y)
        (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2 ^ 2)) x =
        Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) (MvPolynomial.X 0 ^ 2)) x -
          Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) (MvPolynomial.X 2 ^ 2)) x := by
      simp only [map_sub]
      exact (hC _).laplacian_sub (hC _)
    rw [h, laplacian_evalE_X_sq, laplacian_evalE_X_sq, sub_self]

private theorem degTwo_linearIndependent : LinearIndependent ℝ degTwo := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hc : ∀ m : Fin 3 →₀ ℕ, (∑ i, g i • degTwo i).coeff m = 0 := fun m => by rw [hg]; simp
  have e1 := hc (Finsupp.single 0 1 + Finsupp.single 1 1)
  have e2 := hc (Finsupp.single 0 1 + Finsupp.single 2 1)
  have e3 := hc (Finsupp.single 1 1 + Finsupp.single 2 1)
  have e4 := hc (Finsupp.single 1 2)
  have e5 := hc (Finsupp.single 2 2)
  simp only [Fin.sum_univ_five, degTwo, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.X_pow_eq_monomial] at e1 e2 e3 e4 e5
  simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial,
    Finsupp.ext_iff, Fin.forall_fin_succ] at e1 e2 e3 e4 e5
  intro i
  fin_cases i <;> simp <;> linarith

private theorem degTwo_span {H : MvPolynomial (Fin 3) ℝ} (hH : H.IsHomogeneous 2)
    (hharm : ∀ x : E3, Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) H) x = 0) :
    H ∈ Submodule.span ℝ (Set.range degTwo) := by
  have htr := laplacian_evalE_quadratic hH 0
  rw [hharm 0] at htr
  have hc00 : H.coeff (Finsupp.single 0 2) =
      -H.coeff (Finsupp.single 1 2) - H.coeff (Finsupp.single 2 2) := by linarith
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨![H.coeff (Finsupp.single 0 1 + Finsupp.single 1 1),
    H.coeff (Finsupp.single 0 1 + Finsupp.single 2 1),
    H.coeff (Finsupp.single 1 1 + Finsupp.single 2 1),
    -H.coeff (Finsupp.single 1 2), -H.coeff (Finsupp.single 2 2)], ?_⟩
  conv_rhs => rw [eq_of_isHomogeneous_two hH]
  rw [hc00]
  simp [Fin.sum_univ_five, degTwo, MvPolynomial.smul_eq_C_mul, map_sub, map_neg]
  ring

private theorem degTwo_exterior_linearIndependent :
    LinearIndependent ℝ fun (i : Fin 5) (x : E3) =>
      MvPolynomial.eval (WithLp.ofLp x) (degTwo i) / ‖x‖ ^ 5 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hzero : ∑ i, g i • degTwo i = 0 := by
    apply MvPolynomial.funext
    intro z
    set x : E3 := WithLp.toLp 2 z with hx
    have hz : z = WithLp.ofLp x := rfl
    rw [hz, map_zero, map_sum]
    by_cases h0 : x = 0
    · rw [h0]
      simp [Fin.sum_univ_five, degTwo]
    · have hn : ‖x‖ ^ 5 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h0)
      have h := congrFun hg x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      have h' : (∑ i, g i * MvPolynomial.eval (WithLp.ofLp x) (degTwo i)) / ‖x‖ ^ 5 = 0 := by
        rw [Finset.sum_div]; simpa [mul_div_assoc] using h
      rw [div_eq_zero_iff] at h'
      simpa [MvPolynomial.smul_eval] using h'.resolve_right hn
  exact Fintype.linearIndependent_iff.mp degTwo_linearIndependent g hzero

private theorem degTwo_exterior_span {H : MvPolynomial (Fin 3) ℝ} (hH : H.IsHomogeneous 2)
    (hharm : ∀ x : E3, Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) H) x = 0)
    (hY : ∃ ω : E3, ‖ω‖ = 1 ∧ MvPolynomial.eval (WithLp.ofLp ω) H ≠ 0) (R : ℝ → ℝ)
    (hu : HarmonicOnNhd
      (fun x : E3 => R ‖x‖ * MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x)) H) {x | x ≠ 0})
    (hdec : Tendsto (fun x : E3 => R ‖x‖ * MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x)) H)
      (cocompact E3) (𝓝 0)) :
    ∃ c : Fin 5 → ℝ, ∀ x : E3, x ≠ 0 →
      R ‖x‖ * MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x)) H =
        ∑ i, c i * (MvPolynomial.eval (WithLp.ofLp x) (degTwo i) / ‖x‖ ^ 5) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (degTwo_span hH hharm)
  refine ⟨fun i => R 1 * c i, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radial_factor_eq hH hharm hY R hu hdec ‖x‖ hn, mul_assoc,
    (cartesian_identity hH hx).2, ← hc]
  simp only [map_sum, MvPolynomial.smul_eval, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The degree-two exterior field of a harmonic homogeneous quadratic is harmonic away from the
origin: $s^{-5/2}$ solves the radial equation in degree two. -/
private theorem exterior_quadratic_harmonic {H : MvPolynomial (Fin 3) ℝ} (hH : H.IsHomogeneous 2)
    (hharm : ∀ x : E3, Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) H) x = 0) :
    HarmonicOnNhd (fun x : E3 => MvPolynomial.eval (WithLp.ofLp x) H / ‖x‖ ^ 5) {x | x ≠ 0} := by
  set G : ℝ → ℝ := fun s => s ^ (-(5 : ℝ) / 2) with hGdef
  have hGC : ∀ s : ℝ, 0 < s → ContDiffAt ℝ 2 G s :=
    fun s hs => Real.contDiffAt_rpow_const_of_ne hs.ne'
  have hG' : ∀ s : ℝ, deriv G s = -(5 : ℝ) / 2 * s ^ (-(5 : ℝ) / 2 - 1) :=
    fun s => Real.deriv_rpow_const s _
  have hG'' : ∀ s : ℝ, deriv (deriv G) s =
      -(5 : ℝ) / 2 * ((-(5 : ℝ) / 2 - 1) * s ^ (-(5 : ℝ) / 2 - 1 - 1)) := by
    intro s
    have hfun : deriv G = fun t => -(5 : ℝ) / 2 * t ^ (-(5 : ℝ) / 2 - 1) := funext hG'
    rw [hfun, deriv_const_mul_field']
    beta_reduce
    rw [Real.deriv_rpow_const]
  have heq : ∀ z : E3, z ≠ 0 → MvPolynomial.eval (WithLp.ofLp z) H / ‖z‖ ^ 5 =
      G (‖z‖ ^ 2) * MvPolynomial.eval (WithLp.ofLp z) H := by
    intro z hz
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have h5 : (‖z‖ ^ 2) ^ (-(5 : ℝ) / 2) = (‖z‖ ^ 5)⁻¹ := by
      rw [← Real.rpow_natCast_mul hn.le, show ((2 : ℕ) : ℝ) * (-(5 : ℝ) / 2) = -((5 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_neg hn.le, Real.rpow_natCast]
    simp only [hGdef, h5]
    field_simp
  intro x hx
  have hx' : x ≠ 0 := hx
  refine ⟨?_, ?_⟩
  · have hnorm : ContDiffAt ℝ 2 (fun y : E3 => ‖y‖ ^ 5) x := (contDiffAt_norm ℝ hx').pow 5
    have hPC : ContDiffAt ℝ 2 (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) H) x :=
      ((AnalyticOnNhd.eval_mvPolynomial H).contDiff.comp
        (EuclideanSpace.equiv (Fin 3) ℝ).contDiff).contDiffAt
    exact hPC.div hnorm (pow_ne_zero _ (norm_ne_zero_iff.mpr hx'))
  · filter_upwards [isOpen_ne.mem_nhds hx'] with y hy
    have hev : (fun z : E3 => MvPolynomial.eval (WithLp.ofLp z) H / ‖z‖ ^ 5) =ᶠ[𝓝 y]
        fun z => G (‖z‖ ^ 2) * MvPolynomial.eval (WithLp.ofLp z) H := by
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz using heq z hz
    have hs : 0 < ‖y‖ ^ 2 := by
      have := norm_pos_iff.mpr hy
      positivity
    rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_radial_mul_evalE hH (hGC _ hs) (hharm y),
      hG', hG'', Pi.zero_apply]
    have hpow : ‖y‖ ^ 2 * (‖y‖ ^ 2) ^ (-(5 : ℝ) / 2 - 1 - 1) = (‖y‖ ^ 2) ^ (-(5 : ℝ) / 2 - 1) := by
      rw [← Real.rpow_one_add' hs.le (by norm_num)]
      congr 1
      ring
    have hkey : 4 * ‖y‖ ^ 2 *
        (-(5 : ℝ) / 2 * ((-(5 : ℝ) / 2 - 1) * (‖y‖ ^ 2) ^ (-(5 : ℝ) / 2 - 1 - 1))) =
        35 * (‖y‖ ^ 2 * (‖y‖ ^ 2) ^ (-(5 : ℝ) / 2 - 1 - 1)) := by ring
    rw [hkey, hpow]
    push_cast
    ring

/-- The degree-two exterior field of a homogeneous quadratic tends to zero at infinity. -/
private theorem exterior_quadratic_tendsto {H : MvPolynomial (Fin 3) ℝ} (hH : H.IsHomogeneous 2) :
    Tendsto (fun x : E3 => MvPolynomial.eval (WithLp.ofLp x) H / ‖x‖ ^ 5) (cocompact E3) (𝓝 0) := by
  have hPcont : Continuous fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) H :=
    (((AnalyticOnNhd.eval_mvPolynomial H).contDiff (n := 0)).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).contDiff).continuous
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E3) 1).exists_bound_of_continuousOn
    hPcont.continuousOn
  have hbound : ∀ x : E3, x ≠ 0 →
      ‖MvPolynomial.eval (WithLp.ofLp x) H / ‖x‖ ^ 5‖ ≤ M / ‖x‖ ^ 3 := by
    intro x hx
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hω : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E3) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 := hM _ hω
    rw [(cartesian_identity hH hx).1, norm_div, norm_mul, norm_pow, norm_pow, norm_norm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖x‖ ^ 2 * ‖MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x)) H‖ * ‖x‖ ^ 3
        ≤ ‖x‖ ^ 2 * M * ‖x‖ ^ 3 := by gcongr
      _ = M * ‖x‖ ^ 5 := by ring
  refine squeeze_zero_norm' (a := fun x : E3 => M / ‖x‖ ^ 3) ?_ ?_
  · filter_upwards [(isCompact_singleton (x := (0 : E3))).compl_mem_cocompact] with x hx
    exact hbound x hx
  · exact tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num)).comp tendsto_norm_cocompact_atTop)

/-- **The decaying radial branch of a spherical harmonic.** Let $Y$ be a nonzero spherical harmonic
of degree $\ell \ge 0$ on the unit sphere in $\mathbb R^3$, that is, the restriction of a harmonic
homogeneous polynomial $H_\ell$ of that degree. Write $r = |x|$ and $\omega = x/r$. Among harmonic
fields of the form $u(x) = R(r)Y(\omega)$ on $r > 0$, those that tend to zero at infinity have
radial factor $R(r) = Cr^{-\ell-1}$ for $r > 0$, with $C = R(1)$. Normalizing the radial factor by
$R(1) = 1$ gives $r^{-\ell-1}Y(\omega)$. Since $H_\ell(x) = r^\ell Y(\omega)$, the same field in
Cartesian coordinates is $u(x) = H_\ell(x)/|x|^{2\ell+1}$ for $x \ne 0$.

For degree two, the numerators $xy$, $xz$, $yz$, $x^2 - y^2$, $x^2 - z^2$ are harmonic homogeneous
quadratics that form a basis of all of them: they are linearly independent and span. The exterior
fields obtained by dividing each numerator by $r^5$ form an exterior basis: each is a harmonic field
on $r > 0$ that tends to zero at infinity, they are linearly independent, and every field above with
$\ell = 2$ is a linear combination of them on $x \ne 0$.

Here $H_\ell$ is a real polynomial in $x, y, z$ whose polynomial function has zero Laplacian
everywhere, $Y(\omega) = H_\ell(\omega)$ on the unit sphere, and $Y$ is nonzero when $H_\ell$ does
not vanish at some unit vector. A harmonic field on $r > 0$ is twice continuously differentiable
with zero Laplacian near every $x \ne 0$; no regularity of $R$ is assumed. Tending to zero at
infinity is the limit as $|x| \to \infty$.

Source: [Victor Ivrii, *Partial Differential Equations* (§8.1.2, p. 272, Table 8.2; equations
8.1.1–8.1.4, p. 269; Table 8.1, p. 270) (not read; unverified)][ivrii2021pde]. -/
theorem exterior_radial_branch_sphericalHarmonic :
    (∀ {ℓ : ℕ} {H : MvPolynomial (Fin 3) ℝ}, H.IsHomogeneous ℓ →
      (∀ x : E3, Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) H) x = 0) →
      (∃ ω : E3, ‖ω‖ = 1 ∧ MvPolynomial.eval (WithLp.ofLp ω) H ≠ 0) →
      ∀ R : ℝ → ℝ,
        HarmonicOnNhd (fun x : E3 => R ‖x‖ * MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x)) H)
          {x | x ≠ 0} →
        Tendsto (fun x : E3 => R ‖x‖ * MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x)) H)
          (cocompact E3) (𝓝 0) →
        ∀ r : ℝ, 0 < r → R r = R 1 * r ^ (-(ℓ : ℤ) - 1)) ∧
    (∀ {ℓ : ℕ} {H : MvPolynomial (Fin 3) ℝ}, H.IsHomogeneous ℓ → ∀ x : E3, x ≠ 0 →
      MvPolynomial.eval (WithLp.ofLp x) H =
          ‖x‖ ^ ℓ * MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x)) H ∧
        ‖x‖ ^ (-(ℓ : ℤ) - 1) * MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x)) H =
          MvPolynomial.eval (WithLp.ofLp x) H / ‖x‖ ^ (2 * ℓ + 1)) ∧
    ∀ N : Fin 5 → MvPolynomial (Fin 3) ℝ,
      N = ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 2,
        MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2,
        MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2 ^ 2] →
      (∀ i, (N i).IsHomogeneous 2 ∧
        ∀ x : E3, Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) (N i)) x = 0) ∧
      LinearIndependent ℝ N ∧
      (∀ H : MvPolynomial (Fin 3) ℝ, H.IsHomogeneous 2 →
        (∀ x : E3, Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) H) x = 0) →
        H ∈ Submodule.span ℝ (Set.range N)) ∧
      (∀ i, HarmonicOnNhd (fun x : E3 => MvPolynomial.eval (WithLp.ofLp x) (N i) / ‖x‖ ^ 5)
          {x | x ≠ 0} ∧
        Tendsto (fun x : E3 => MvPolynomial.eval (WithLp.ofLp x) (N i) / ‖x‖ ^ 5)
          (cocompact E3) (𝓝 0)) ∧
      LinearIndependent ℝ
        (fun (i : Fin 5) (x : E3) => MvPolynomial.eval (WithLp.ofLp x) (N i) / ‖x‖ ^ 5) ∧
      ∀ H : MvPolynomial (Fin 3) ℝ, H.IsHomogeneous 2 →
        (∀ x : E3, Δ (fun y : E3 => MvPolynomial.eval (WithLp.ofLp y) H) x = 0) →
        (∃ ω : E3, ‖ω‖ = 1 ∧ MvPolynomial.eval (WithLp.ofLp ω) H ≠ 0) →
        ∀ R : ℝ → ℝ,
          HarmonicOnNhd (fun x : E3 => R ‖x‖ * MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x)) H)
            {x | x ≠ 0} →
          Tendsto (fun x : E3 => R ‖x‖ * MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x)) H)
            (cocompact E3) (𝓝 0) →
          ∃ c : Fin 5 → ℝ, ∀ x : E3, x ≠ 0 →
            R ‖x‖ * MvPolynomial.eval (WithLp.ofLp (‖x‖⁻¹ • x)) H =
              ∑ i, c i * (MvPolynomial.eval (WithLp.ofLp x) (N i) / ‖x‖ ^ 5) := by
  refine ⟨fun hH hharm hY R hu hdec => radial_factor_eq hH hharm hY R hu hdec,
    fun hH x hx => cartesian_identity hH hx, ?_⟩
  rintro N rfl
  exact ⟨fun i => ⟨degTwo_isHomogeneous i, degTwo_harmonic i⟩, degTwo_linearIndependent,
    fun H hH hharm => degTwo_span hH hharm,
    fun i => ⟨exterior_quadratic_harmonic (degTwo_isHomogeneous i) (degTwo_harmonic i),
      exterior_quadratic_tendsto (degTwo_isHomogeneous i)⟩, degTwo_exterior_linearIndependent,
    fun H hH hharm hY R hu hdec => degTwo_exterior_span hH hharm hY R hu hdec⟩

end MathlibExt.Analysis.InnerProductSpace
