/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import MathlibExt.Analysis.PDE.HarmonicDecay

/-!
# Balancing the opposite-edge fluxes of a harmonic function on a rectangle

Let $R = (0, a) \times (0, b)$ with $a, b > 0$, and let $u$ be a real function that is $C^2$ on a
neighbourhood of the closed rectangle and harmonic on $R$. The signed fluxes of the two pairs of
opposite sides,

$$X = \int_0^b \bigl(u_x(a, y) - u_x(0, y)\bigr)\,dy, \qquad
  Y = \int_0^a \bigl(u_y(x, b) - u_y(x, 0)\bigr)\,dx,$$

add up to zero, by the divergence theorem applied to the gradient of $u$. They need not vanish
separately: for the harmonic polynomial $x^2 - y^2$ they are $2ab$ and $-2ab$. Subtracting the
multiple $X/(2ab)$ of $x^2 - y^2$ from $u$ gives a harmonic function for which both pair fluxes
vanish.

## Main results

* `MathlibExt.Analysis.PotentialTheory.rectangle_flux_balance`: the two pair fluxes add up to zero,
  the fluxes of $x^2 - y^2$ are $2ab$ and $-2ab$, and subtracting a multiple of $x^2 - y^2$ makes
  both pair fluxes vanish.

## Implementation notes

The plane is `EuclideanSpace ℝ (Fin 2)`, the point $(x, y)$ is `!₂[x, y]`, the derivatives $u_x$
and $u_y$ are `fderiv ℝ u p` applied to the standard basis vectors `EuclideanSpace.single 0 1` and
`EuclideanSpace.single 1 1`, and harmonicity is `IsHarmonicOn`. The flux identity comes from
Mathlib's divergence theorem on rectangles in `ℝ × ℝ`
(`integral_divergence_prod_Icc_of_hasFDerivAt_of_le`), applied to $(u_x, u_y)$ transported along
the linear isomorphism $(x, y) \mapsto$ `!₂[x, y]`; its integrand is the Laplacian of $u$, which
vanishes on the open rectangle, whose complement in the closed rectangle is a null set.

## References

* [V. Ivrii, *Partial Differential Equations* (§6.2.4, Remark 6.2.3(c), (6.2.37)–(6.2.38),
  p. 218)][ivrii2026pde]
-/

@[expose] public section

namespace MathlibExt.Analysis.PotentialTheory

open MeasureTheory Set
open MathlibExt.Analysis.AMR22Problem3027Wanted (IsHarmonicOn)

/- The linear isomorphism `(x, y) ↦ !₂[x, y]` from `ℝ × ℝ` to the Euclidean plane. -/
private noncomputable def toPlane : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm : ℝ × ℝ →L[ℝ] Fin 2 → ℝ)

private theorem toPlane_apply (z : ℝ × ℝ) : toPlane z = !₂[z.1, z.2] := by
  ext i; fin_cases i <;> simp [toPlane]

private theorem toPlane_one_zero : toPlane (1, 0) = EuclideanSpace.single 0 1 := by
  rw [toPlane_apply]; ext i; fin_cases i <;> simp

private theorem toPlane_zero_one : toPlane (0, 1) = EuclideanSpace.single 1 1 := by
  rw [toPlane_apply]; ext i; fin_cases i <;> simp

/- The divergence theorem for the gradient of a function that is `C²` on a neighbourhood of the
closed rectangle `[0, a] × [0, b]` and whose Laplacian vanishes on the open rectangle: the fluxes
of the two pairs of opposite sides add up to zero. -/
private theorem flux_sum_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hRU : ∀ x y : ℝ, 0 ≤ x → x ≤ a → 0 ≤ y → y ≤ b → (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ∈ U)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hΔ : ∀ x y : ℝ, 0 < x → x < a → 0 < y → y < b →
      ∑ i : Fin 2, iteratedFDeriv ℝ 2 u !₂[x, y]
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = 0) :
    (∫ y in (0 : ℝ)..b, (fderiv ℝ u !₂[a, y] (EuclideanSpace.single 0 1) -
        fderiv ℝ u !₂[0, y] (EuclideanSpace.single 0 1))) +
      (∫ x in (0 : ℝ)..a, (fderiv ℝ u !₂[x, b] (EuclideanSpace.single 1 1) -
        fderiv ℝ u !₂[x, 0] (EuclideanSpace.single 1 1))) = 0 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hU' : ∀ z : ℝ × ℝ, z ∈ Icc ((0 : ℝ), (0 : ℝ)) (a, b) → toPlane z ∈ U := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hy0⟩, ⟨hxa, hyb⟩⟩
    rw [toPlane_apply]
    exact hRU x y hx0 hxa hy0 hyb
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by norm_num)
  have hcont : ContinuousOn (fderiv ℝ u) U := hu.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hD : ∀ p ∈ U, HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) p := fun p hp =>
    ((hu1.differentiableOn one_ne_zero p hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  let f : ℝ × ℝ → ℝ := fun z => fderiv ℝ u (toPlane z) e₀
  let g : ℝ × ℝ → ℝ := fun z => fderiv ℝ u (toPlane z) e₁
  let f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun z =>
    ((fderiv ℝ (fderiv ℝ u) (toPlane z)).comp toPlane).flip e₀
  let g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun z =>
    ((fderiv ℝ (fderiv ℝ u) (toPlane z)).comp toPlane).flip e₁
  have hderiv : ∀ (v : EuclideanSpace ℝ (Fin 2)) (z : ℝ × ℝ), toPlane z ∈ U →
      HasFDerivAt (fun z => fderiv ℝ u (toPlane z) v)
        (((fderiv ℝ (fderiv ℝ u) (toPlane z)).comp toPlane).flip v) z := by
    intro v z hz
    have hc : HasFDerivAt (fun z => fderiv ℝ u (toPlane z))
        ((fderiv ℝ (fderiv ℝ u) (toPlane z)).comp toPlane) z :=
      (hD _ hz).comp z toPlane.hasFDerivAt
    exact (HasFDerivAt.clm_apply hc (hasFDerivAt_const v z)).congr_fderiv
      (ContinuousLinearMap.ext fun w => by simp)
  have hint : ∀ z ∈ Ioo 0 a ×ˢ Ioo 0 b, f' z (1, 0) + g' z (0, 1) = 0 := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hxa⟩, ⟨hy0, hyb⟩⟩
    have h := hΔ x y hx0 hxa hy0 hyb
    simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    simp only [f', g', ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply]
    rw [toPlane_one_zero, toPlane_zero_one, toPlane_apply]
    exact h
  have hae : ∀ᵐ z ∂(volume.restrict (Icc ((0 : ℝ), (0 : ℝ)) (a, b))),
      z ∈ Ioo 0 a ×ˢ Ioo 0 b := by
    rw [Measure.restrict_congr_set (show Icc ((0 : ℝ), (0 : ℝ)) (a, b) =ᵐ[volume]
        Ioo 0 a ×ˢ Ioo 0 b by
      rw [Set.Icc_prod_eq, Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm Ioo_ae_eq_Icc.symm)]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hzero : (fun z => f' z (1, 0) + g' z (0, 1)) =ᵐ[volume.restrict
      (Icc ((0 : ℝ), (0 : ℝ)) (a, b))] 0 := by
    filter_upwards [hae] with z hz
    exact hint z hz
  have hsub : Ioo 0 a ×ˢ Ioo 0 b ⊆ Icc ((0 : ℝ), (0 : ℝ)) (a, b) := by
    rw [Set.Icc_prod_eq]
    exact Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g f' g' ((0 : ℝ), (0 : ℝ)) (a, b)
    (Prod.mk_le_mk.2 ⟨ha.le, hb.le⟩)
    ((hcont.comp toPlane.continuous.continuousOn hU').clm_apply continuousOn_const)
    ((hcont.comp toPlane.continuous.continuousOn hU').clm_apply continuousOn_const)
    (fun z hz => hderiv e₀ z (hU' z (hsub hz)))
    (fun z hz => hderiv e₁ z (hU' z (hsub hz)))
    (integrableOn_zero.congr_fun_ae hzero.symm)
  rw [integral_eq_zero_of_ae hzero] at hdiv
  have hcf : ∀ x₀ : ℝ, 0 ≤ x₀ → x₀ ≤ a → IntervalIntegrable (fun y => f (x₀, y)) volume 0 b := by
    intro x₀ h0 ha'
    refine ContinuousOn.intervalIntegrable ?_
    refine (hcont.comp (toPlane.continuous.comp (Continuous.prodMk_right x₀)).continuousOn
      ?_).clm_apply continuousOn_const
    intro y hy
    rw [Set.uIcc_of_le hb.le] at hy
    exact hU' _ ⟨⟨h0, hy.1⟩, ⟨ha', hy.2⟩⟩
  have hcg : ∀ y₀ : ℝ, 0 ≤ y₀ → y₀ ≤ b → IntervalIntegrable (fun x => g (x, y₀)) volume 0 a := by
    intro y₀ h0 hb'
    refine ContinuousOn.intervalIntegrable ?_
    refine (hcont.comp (toPlane.continuous.comp (Continuous.prodMk_left y₀)).continuousOn
      ?_).clm_apply continuousOn_const
    intro x hx
    rw [Set.uIcc_of_le ha.le] at hx
    exact hU' _ ⟨⟨hx.1, h0⟩, ⟨hx.2, hb'⟩⟩
  have h1 : (∫ y in (0 : ℝ)..b, (fderiv ℝ u !₂[a, y] e₀ - fderiv ℝ u !₂[0, y] e₀)) =
      (∫ y in (0 : ℝ)..b, f (a, y)) - ∫ y in (0 : ℝ)..b, f (0, y) := by
    rw [← intervalIntegral.integral_sub (hcf a ha.le le_rfl) (hcf 0 le_rfl ha.le)]
    simp only [f, toPlane_apply]
  have h2 : (∫ x in (0 : ℝ)..a, (fderiv ℝ u !₂[x, b] e₁ - fderiv ℝ u !₂[x, 0] e₁)) =
      (∫ x in (0 : ℝ)..a, g (x, b)) - ∫ x in (0 : ℝ)..a, g (x, 0) := by
    rw [← intervalIntegral.integral_sub (hcg b hb.le le_rfl) (hcg 0 le_rfl hb.le)]
    simp only [g, toPlane_apply]
  rw [h1, h2]
  linarith

/- The derivative of $x^2 - y^2$ on the Euclidean plane. -/
private theorem hasFDerivAt_sq_sub_sq (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) => p 0 ^ 2 - p 1 ^ 2)
      ((2 * p 0) • EuclideanSpace.proj 0 - (2 * p 1) • EuclideanSpace.proj 1 :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p := by
  have h0 := HasFDerivAt.pow ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := p)) 2
  have h1 := HasFDerivAt.pow ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := p)) 2
  exact (HasFDerivAt.sub h0 h1).congr_fderiv (by ext v; simp)

/- The second derivative of $x^2 - y^2$ on the Euclidean plane. -/
private theorem hasFDerivAt_fderiv_sq_sub_sq (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0 ^ 2 - p 1 ^ 2))
      (((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) p := by
  have hf : fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0 ^ 2 - p 1 ^ 2) =
      fun p => (2 * p 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
        (2 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :=
    funext fun p => (hasFDerivAt_sq_sub_sq p).fderiv
  rw [hf]
  have h0 := HasFDerivAt.const_mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := p)) (2 : ℝ)
  have h1 := HasFDerivAt.const_mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := p)) (2 : ℝ)
  exact HasFDerivAt.sub (HasFDerivAt.smul_const h0 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
    (HasFDerivAt.smul_const h1 (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))

/-- **Balancing opposite-edge fluxes of a harmonic function.** Let $a, b > 0$, let
$R = (0, a) \times (0, b)$, and let $u$ be a real function on the plane that is $C^2$ on an open
set $U$ containing the closed rectangle $[0, a] \times [0, b]$ and harmonic on $R$. Write $u_x$
and $u_y$ for the derivatives of $u$ in the increasing coordinate directions, and, for a function
$w$, write

$$X(w) = \int_0^b \bigl(w_x(a, y) - w_x(0, y)\bigr)\,dy, \qquad
  Y(w) = \int_0^a \bigl(w_y(x, b) - w_y(x, 0)\bigr)\,dx$$

for the signed fluxes of the two pairs of opposite sides. Then:

* $X(u) + Y(u) = 0$;
* the pairs need not balance separately: $q = x^2 - y^2$ is harmonic on $R$, with
  $X(q) = 2ab$ and $Y(q) = -2ab$;
* subtracting a multiple of $q$ makes both pair fluxes vanish: for some real $c$, the function
  $u - cq$ is harmonic on $R$ and $X(u - cq) = Y(u - cq) = 0$.

Source: [V. Ivrii, *Partial Differential Equations* (§6.2.4, Remark 6.2.3(c), (6.2.37)–(6.2.38),
p. 218)][ivrii2026pde], which states the compatibility condition $X + Y = 0$ for the Neumann
problem on the rectangle and reduces the two separate conditions to it with $v = x^2 - y^2$. -/
theorem rectangle_flux_balance {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hRU : {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ≤ a ∧ 0 ≤ p 1 ∧ p 1 ≤ b} ⊆ U)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (harm : IsHarmonicOn {p | 0 < p 0 ∧ p 0 < a ∧ 0 < p 1 ∧ p 1 < b} u) :
    let X : (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ := fun w =>
      ∫ y in (0 : ℝ)..b, (fderiv ℝ w !₂[a, y] (EuclideanSpace.single 0 1) -
        fderiv ℝ w !₂[0, y] (EuclideanSpace.single 0 1))
    let Y : (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ := fun w =>
      ∫ x in (0 : ℝ)..a, (fderiv ℝ w !₂[x, b] (EuclideanSpace.single 1 1) -
        fderiv ℝ w !₂[x, 0] (EuclideanSpace.single 1 1))
    let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => p 0 ^ 2 - p 1 ^ 2
    X u + Y u = 0 ∧
      IsHarmonicOn {p | 0 < p 0 ∧ p 0 < a ∧ 0 < p 1 ∧ p 1 < b} q ∧
      X q = 2 * a * b ∧ Y q = -(2 * a * b) ∧
      ∃ c : ℝ, IsHarmonicOn {p | 0 < p 0 ∧ p 0 < a ∧ 0 < p 1 ∧ p 1 < b} (fun p => u p - c * q p) ∧
        X (fun p => u p - c * q p) = 0 ∧ Y (fun p => u p - c * q p) = 0 := by
  intro X Y q
  set R : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 0 ∧ p 0 < a ∧ 0 < p 1 ∧ p 1 < b}
  have hmem : ∀ x y : ℝ, 0 ≤ x → x ≤ a → 0 ≤ y → y ≤ b →
      (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ∈ U := fun x y h1 h2 h3 h4 =>
    hRU (by simp [h1, h2, h3, h4])
  have hRsub : R ⊆ U := fun p hp => hRU ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩
  have hdu : ∀ p ∈ U, HasFDerivAt u (fderiv ℝ u p) p := fun p hp =>
    ((hu.differentiableOn (by norm_num) p hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  have hcont : ContinuousOn (fderiv ℝ u) U := hu.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hqd : ∀ p, HasFDerivAt q ((2 * p 0) • EuclideanSpace.proj 0 - (2 * p 1) •
      EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p := hasFDerivAt_sq_sub_sq
  have hqc : ContDiff ℝ 2 q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  -- the Laplacian of `q` vanishes everywhere
  have hqΔ : ∀ p, ∑ i : Fin 2, iteratedFDeriv ℝ 2 q p
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = 0 := by
    intro p
    simp only [q, Fin.sum_univ_two, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, (hasFDerivAt_fderiv_sq_sub_sq p).fderiv]
    simp
  have hqharm : IsHarmonicOn R q := ⟨hqc.contDiffOn, fun p _ => hqΔ p⟩
  -- fluxes of `u` and of the corrections
  have hXint : IntervalIntegrable (fun y => fderiv ℝ u !₂[a, y] (EuclideanSpace.single 0 1) -
      fderiv ℝ u !₂[0, y] (EuclideanSpace.single 0 1)) volume 0 b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hb.le]
    refine ContinuousOn.sub ?_ ?_ <;>
    · refine (hcont.comp (by fun_prop) ?_).clm_apply continuousOn_const
      intro y hy
      first
        | exact hmem a y ha.le le_rfl hy.1 hy.2
        | exact hmem 0 y le_rfl ha.le hy.1 hy.2
  have hYint : IntervalIntegrable (fun x => fderiv ℝ u !₂[x, b] (EuclideanSpace.single 1 1) -
      fderiv ℝ u !₂[x, 0] (EuclideanSpace.single 1 1)) volume 0 a := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ha.le]
    refine ContinuousOn.sub ?_ ?_ <;>
    · refine (hcont.comp (by fun_prop) ?_).clm_apply continuousOn_const
      intro x hx
      first
        | exact hmem x b hx.1 hx.2 hb.le le_rfl
        | exact hmem x 0 hx.1 hx.2 le_rfl hb.le
  have hsum : X u + Y u = 0 :=
    flux_sum_eq_zero ha hb hU hmem hu fun x y h1 h2 h3 h4 =>
      harm.2 _ (by simp [R, h1, h2, h3, h4])
  have hXq : X q = 2 * a * b := by
    simp only [X, (hqd _).fderiv]
    simp
    ring
  have hYq : Y q = -(2 * a * b) := by
    simp only [Y, (hqd _).fderiv]
    simp
    ring
  have he₀₀ : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (EuclideanSpace.single 0 1) = 1 := by simp
  have he₁₀ : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) (EuclideanSpace.single 0 1) = 0 := by simp
  have he₀₁ : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (EuclideanSpace.single 1 1) = 0 := by simp
  have he₁₁ : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) (EuclideanSpace.single 1 1) = 1 := by simp
  have hwd : ∀ (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)), p ∈ U →
      fderiv ℝ (fun p => u p - c * q p) p = fderiv ℝ u p - c • ((2 * p 0) •
        EuclideanSpace.proj 0 - (2 * p 1) • EuclideanSpace.proj 1) := fun c p hp =>
    ((hdu p hp).sub ((hqd p).const_mul c)).fderiv
  have hXw : ∀ c : ℝ, X (fun p => u p - c * q p) = X u - c * (2 * a * b) := by
    intro c
    have hcongr : ∀ y ∈ Set.uIcc 0 b,
        fderiv ℝ (fun p => u p - c * q p) !₂[a, y] (EuclideanSpace.single 0 1) -
          fderiv ℝ (fun p => u p - c * q p) !₂[0, y] (EuclideanSpace.single 0 1) =
        (fderiv ℝ u !₂[a, y] (EuclideanSpace.single 0 1) -
          fderiv ℝ u !₂[0, y] (EuclideanSpace.single 0 1)) - c * (2 * a) := by
      intro y hy
      rw [Set.uIcc_of_le hb.le] at hy
      rw [hwd c _ (hmem a y ha.le le_rfl hy.1 hy.2), hwd c _ (hmem 0 y le_rfl ha.le hy.1 hy.2)]
      simp only [sub_apply, smul_apply, smul_eq_mul, he₀₀, he₁₀]
      simp only [Matrix.cons_val_zero]
      ring
    simp only [X]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hXint
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  have hYw : ∀ c : ℝ, Y (fun p => u p - c * q p) = Y u + c * (2 * a * b) := by
    intro c
    have hcongr : ∀ x ∈ Set.uIcc 0 a,
        fderiv ℝ (fun p => u p - c * q p) !₂[x, b] (EuclideanSpace.single 1 1) -
          fderiv ℝ (fun p => u p - c * q p) !₂[x, 0] (EuclideanSpace.single 1 1) =
        (fderiv ℝ u !₂[x, b] (EuclideanSpace.single 1 1) -
          fderiv ℝ u !₂[x, 0] (EuclideanSpace.single 1 1)) + c * (2 * b) := by
      intro x hx
      rw [Set.uIcc_of_le ha.le] at hx
      rw [hwd c _ (hmem x b hx.1 hx.2 hb.le le_rfl), hwd c _ (hmem x 0 hx.1 hx.2 le_rfl hb.le)]
      simp only [sub_apply, smul_apply, smul_eq_mul, he₀₁, he₁₁]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    simp only [Y]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hYint
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  have hw : ∀ c : ℝ, IsHarmonicOn R (fun p => u p - c * q p) := by
    intro c
    refine ⟨ContDiffOn.sub (hu.mono hRsub) (contDiffOn_const.mul hqc.contDiffOn), fun p hp => ?_⟩
    have hup : ContDiffAt ℝ 2 u p := hu.contDiffAt (hU.mem_nhds (hRsub hp))
    have hfun : (fun p => u p - c * q p) = u - c • q := by
      funext p; simp [smul_eq_mul]
    rw [hfun, iteratedFDeriv_sub_apply (f := u) (g := c • q) hup (hqc.contDiffAt.const_smul c),
      iteratedFDeriv_const_smul_apply hqc.contDiffAt]
    have h1 := harm.2 p hp
    have h2 := hqΔ p
    simp only [sub_apply, smul_apply, Finset.sum_sub_distrib, ← Finset.smul_sum, h1, h2,
      smul_zero, sub_zero]
  have hab : 2 * a * b ≠ 0 := by positivity
  refine ⟨hsum, hqharm, hXq, hYq, X u / (2 * a * b), hw _, ?_, ?_⟩
  · rw [hXw]
    field_simp
    ring
  · rw [hYw]
    field_simp
    linarith

end MathlibExt.Analysis.PotentialTheory
