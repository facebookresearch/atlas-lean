/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import MathlibExt.Analysis.Complex.ResidueTheorem
public import MathlibExt.Analysis.Complex.TaylorRemainder

/-!
# Hermite's interpolation formula on circles

Let `S` and `T` be natural numbers, let `-1/2 < ε < 1/2`, and let
`P = ∏_{j = 1 - S}^{S - 1} (X - j)` and `Q = P^T`. Let `Γ` be the circle `|ζ| = S` and `Γ_j` the
circle `|ζ - j| = 1/2 - ε`. For a function `f` holomorphic on a neighbourhood of the closed disc
`|ζ| ≤ S` and a point `z` with `|z| < S` and `|z - j| > 1/2 - ε` for `|j| < S`,

$$\frac{f(z)}{Q(z)} = \frac{1}{2 i \pi} \int_\Gamma \frac{f(\zeta)}{Q(\zeta)}
\frac{d\zeta}{\zeta - z}
- \frac{1}{2 i \pi} \sum_{j = 1 - S}^{S - 1} \sum_{\ell = 0}^{T - 1} \frac{f^{(\ell)}(j)}{\ell!}
\int_{\Gamma_j} \frac{(\zeta - j)^\ell}{Q(\zeta)} \frac{d\zeta}{\zeta - z}.$$

É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, read in
arXiv:1105.1230v1, start their proof of Proposition 5.1 (p. 15) from this formula, with `S ≥ 2`,
as Cijsouw and Waldschmidt do. The case `T ≥ 1`, `0 < ε < 1/2`, `f` entire is a
special case of the statement here.

The proof: for `T = 0` we have `Q = 1` and the formula is Cauchy's. Otherwise, the identity
`1/(Q(ζ)(ζ - z)) = 1/(Q(z)(ζ - z)) - D_z Q(ζ)/(Q(z) Q(ζ))`, with `D_z Q = dslope Q z` entire,
separates the pole at `z`, where Cauchy's formula applies. Let `U` be the open set where `f` is
analytic. It contains the closed disc, hence every closed disc `|ζ - j| ≤ 1/2 - ε`, since
`1/2 - ε < 1`. The integral of `f D_z Q`, which is holomorphic on `U`, divided by `Q` over `Γ` is
the sum of its integrals over the `Γ_j` (`Complex.curveIntegral_eq_sum_circleIntegral`, with the
winding numbers of the circles; points outside `U` lie outside the closed disc and have winding
number `0`). On `Γ_j`, `f = ∑_{ℓ < T} f^{(ℓ)}(j)/ℓ! (ζ - j)^ℓ + h_j (ζ - j)^T` with `h_j`
holomorphic on `U` (`Complex.exists_taylor_remainder_circleIntegral`), and the last term
contributes nothing.

## Main results

* `Complex.hermite_interpolation_formula_circles`: Hermite's interpolation formula on circles.
-/

@[expose] public section

open Metric Finset Polynomial
open scoped Real Nat

namespace Complex

/-- **Hermite's interpolation formula on circles.** Let `S` and `T` be natural numbers, `ε` a
real number with `-1/2 < ε < 1/2`, `P = ∏_{j = 1 - S}^{S - 1} (X - j)` and `Q = P^T`.
Let `Γ` be the circle `|ζ| = S` and, for `|j| < S`, `Γ_j` the circle `|ζ - j| = 1/2 - ε`, all
positively oriented. For every function `f` holomorphic on a neighbourhood of the closed disc
`|ζ| ≤ S` and every `z ∈ ℂ` with `|z| < S` and `|z - j| > 1/2 - ε` for `1 - S ≤ j ≤ S - 1`,

$$\frac{f(z)}{Q(z)} = \frac{1}{2 i \pi} \int_\Gamma \frac{f(\zeta)}{Q(\zeta)}
\frac{d\zeta}{\zeta - z}
- \frac{1}{2 i \pi} \sum_{j = 1 - S}^{S - 1} \sum_{\ell = 0}^{T - 1} \frac{f^{(\ell)}(j)}{\ell!}
\int_{\Gamma_j} \frac{(\zeta - j)^\ell}{Q(\zeta)} \frac{d\zeta}{\zeta - z}.$$

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), read in arXiv:1105.1230v1, the proof of Proposition 5.1, p. 15,
where the formula is credited to Cijsouw and Waldschmidt and `S ≥ 2`; the formula holds for every
`S`. The case `T ≥ 1`, `0 < ε < 1/2`, `f` entire is a special case. The proof here
is derived: Cauchy's formula at `z`, the deformation of `Γ` into the `Γ_j`, and the Taylor
expansion of `f` at each `j`. -/
theorem hermite_interpolation_formula_circles {S T : ℕ} {ε : ℝ}
    (hε0 : -(1 / 2) < ε) (hε : ε < 1 / 2) {P : ℤ[X]} (hP : P = ∏ j ∈ Ioo (-(S : ℤ)) S, (X - C j))
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 S)) {z : ℂ} (hz : ‖z‖ < S)
    (hzj : ∀ j ∈ Ioo (-(S : ℤ)) S, 1 / 2 - ε < ‖z - j‖) :
    f z / aeval z P ^ T =
      (2 * π * I)⁻¹ * (∮ ζ in C(0, S), f ζ / aeval ζ P ^ T / (ζ - z)) -
        (2 * π * I)⁻¹ * ∑ j ∈ Ioo (-(S : ℤ)) S, ∑ l ∈ range T, iteratedDeriv l f j / l ! *
          ∮ ζ in C(j, 1 / 2 - ε), (ζ - j) ^ l / aeval ζ P ^ T / (ζ - z) := by
  set U : Set ℂ := {ζ | AnalyticAt ℂ f ζ}
  have hUo : IsOpen U := isOpen_analyticAt ℂ f
  have hBU : closedBall (0 : ℂ) S ⊆ U := fun ζ hζ => hf ζ hζ
  have hfU : DifferentiableOn ℂ f U := fun ζ hζ =>
    (show AnalyticAt ℂ f ζ from hζ).differentiableAt.differentiableWithinAt
  have hfB : DifferentiableOn ℂ f (closedBall 0 S) := hfU.mono hBU
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hzball : z ∈ ball (0 : ℂ) S := by rwa [mem_ball, dist_zero_right]
    have h := hfB.circleIntegral_sub_inv_smul hzball
    rw [smul_eq_mul] at h
    have e : (∮ ζ in C(0, (S : ℝ)), f ζ / (ζ - z)) = 2 * π * I * f z := by
      rw [← h]
      exact circleIntegral.integral_congr (Nat.cast_nonneg _) fun ζ _ => by
        simp only [smul_eq_mul, div_eq_inv_mul]
    simp only [pow_zero, div_one, range_zero, sum_empty, sum_const_zero, mul_zero, sub_zero, e]
    field_simp [two_pi_I_ne_zero]
  obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, by omega⟩
  set s := Ioo (-(S : ℤ)) S with hs_def
  set r := 1 / 2 - ε with hr_def
  have hr : 0 < r := by rw [hr_def]; linarith
  set Q : ℂ → ℂ := fun ζ => ∏ j ∈ s, (ζ - j) ^ (m + 1) with hQ_def
  have hQ : ∀ ζ : ℂ, aeval ζ P ^ (m + 1) = Q ζ := fun ζ => by
    rw [hP, map_prod, ← prod_pow]
    simp [hQ_def]
  simp only [hQ]
  have hQd : Differentiable ℂ Q :=
    Differentiable.fun_finsetProd fun j _ => (differentiable_id.sub_const _).pow _
  have hQne : ∀ ζ : ℂ, (∀ j ∈ s, ζ ≠ (j : ℂ)) → Q ζ ≠ 0 := fun ζ h =>
    prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ (sub_ne_zero.2 (h j hj))
  -- Cauchy's theorem on a closed disc.
  have hzero : ∀ {F : ℂ → ℂ} {c : ℂ} {R : ℝ}, 0 ≤ R → DifferentiableOn ℂ F (closedBall c R) →
      ∮ ζ in C(c, R), F ζ = 0 := fun hR hF =>
    (hF.diffContOnCl_ball subset_rfl).circleIntegral_eq_zero hR
  have hball : ∀ j ∈ s, (j : ℂ) ∈ ball (0 : ℂ) S := by
    intro j hj
    rw [hs_def, mem_Ioo] at hj
    rw [mem_ball, dist_zero_right, norm_intCast, abs_lt]
    exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
  have hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → r < dist (a : ℂ) (b : ℂ) := by
    intro a _ b _ hab
    rw [dist_eq_norm, ← Int.cast_sub, norm_intCast]
    have : (1 : ℝ) ≤ |((a - b : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hab)
    linarith
  have hzball : z ∈ ball (0 : ℂ) S := by rwa [mem_ball, dist_zero_right]
  have hQz : Q z ≠ 0 := hQne z fun j hj h => by
    have := hzj j hj
    rw [h, sub_self, norm_zero] at this
    linarith
  -- The outer and inner circles avoid every pole and `z`; the closed disc about `j` avoids `z` and
  -- all poles other than `j`.
  have hΓ : ∀ ζ ∈ sphere (0 : ℂ) S, (∀ j ∈ s, ζ ≠ (j : ℂ)) ∧ ζ ≠ z := by
    intro ζ hζ
    rw [mem_sphere, dist_zero_right] at hζ
    refine ⟨fun j hj h => ?_, fun h => ?_⟩
    · have := hball j hj
      rw [mem_ball, dist_zero_right, ← h, hζ] at this
      exact lt_irrefl _ this
    · rw [h] at hζ
      linarith
  have hΓj : ∀ j ∈ s, ∀ ζ ∈ closedBall (j : ℂ) r, (∀ i ∈ s, i ≠ j → ζ ≠ (i : ℂ)) ∧ ζ ≠ z := by
    intro j hj ζ hζ
    rw [mem_closedBall] at hζ
    refine ⟨fun i hi hij h => ?_, fun h => ?_⟩
    · have := hsep i hi j hj hij
      rw [← h] at this
      linarith
    · have := hzj j hj
      rw [← h, ← dist_eq_norm] at this
      linarith
  have hsph : ∀ j ∈ s, ∀ ζ ∈ sphere (j : ℂ) r, ∀ i ∈ s, ζ ≠ (i : ℂ) := by
    intro j hj ζ hζ i hi h
    by_cases hij : i = j
    · rw [mem_sphere, h, hij, dist_self] at hζ
      linarith
    · exact (hΓj j hj ζ (sphere_subset_closedBall hζ)).1 i hi hij h
  have hr1 : r < 1 := by rw [hr_def]; linarith
  have hjB : ∀ j ∈ s, closedBall (j : ℂ) r ⊆ closedBall 0 S := by
    intro j hj ζ hζ
    rw [hs_def, mem_Ioo] at hj
    have h1 : -(S : ℤ) + 1 ≤ j := by omega
    have h2 : j + 1 ≤ (S : ℤ) := by omega
    have h1' : -(S : ℝ) + 1 ≤ j := by exact_mod_cast h1
    have h2' : (j : ℝ) + 1 ≤ S := by exact_mod_cast h2
    have hj' : ‖(j : ℂ)‖ ≤ S - 1 := by
      rw [norm_intCast, abs_le]
      constructor <;> linarith
    rw [mem_closedBall, dist_eq_norm] at hζ
    rw [mem_closedBall, dist_zero_right]
    calc ‖ζ‖ = ‖(ζ - j) + j‖ := by rw [sub_add_cancel]
      _ ≤ ‖ζ - j‖ + ‖(j : ℂ)‖ := norm_add_le _ _
      _ ≤ S := by linarith
  -- Deforming `Γ` into the `Γ_j`: each pole has winding number `1` for `Γ` and for its own
  -- small circle, and `0` for the others.
  have hdeform : ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g U →
      ∮ ζ in C(0, S), g ζ / Q ζ = ∑ j ∈ s, ∮ ζ in C(j, r), g ζ / Q ζ := by
    intro g hg
    have hΩ : IsOpen ({ζ : ℂ | Q ζ ≠ 0} ∩ U) :=
      (isOpen_ne_fun hQd.continuous continuous_const).inter hUo
    have key := curveIntegral_eq_sum_circleIntegral hΩ (isPiecewiseC1_circlePath 0 S)
      (fun ζ hζ => by
        have h := range_circlePath_subset 0 S hζ
        rw [abs_of_nonneg (Nat.cast_nonneg _)] at h
        exact ⟨hQne ζ (hΓ ζ h).1, hBU (sphere_subset_closedBall h)⟩)
      (F := s.image (Int.cast : ℤ → ℂ)) (r := fun _ => r)
      (fun a ha ζ hζ => by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 ha
        rw [abs_of_pos hr] at hζ
        exact ⟨hQne ζ (hsph j hj ζ hζ), hBU (hjB j hj (sphere_subset_closedBall hζ))⟩)
      (fun ζ hζ => by
        by_cases hζU : ζ ∈ U
        swap
        · have hζB : ζ ∉ closedBall (0 : ℂ) S := fun h => hζU (hBU h)
          rw [windingNumber_circlePath_of_notMem_closedBall (Nat.cast_nonneg _) hζB]
          symm
          refine sum_eq_zero fun b hb => ?_
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
          exact windingNumber_circlePath_of_notMem_closedBall hr.le fun h => hζB (hjB i hi h)
        replace hζ : ζ ∉ {ζ : ℂ | Q ζ ≠ 0} := fun h => hζ ⟨h, hζU⟩
        simp only [Set.mem_ofPred_eq, not_not, hQ_def, prod_eq_zero_iff, pow_eq_zero_iff,
          Nat.succ_ne_zero, ne_eq, not_false_eq_true, sub_eq_zero] at hζ
        obtain ⟨j, hj, rfl⟩ := hζ
        rw [windingNumber_circlePath_of_mem_ball (hball j hj),
          sum_eq_single (j : ℂ) (fun b hb hbj => ?_) (fun h => absurd (mem_image_of_mem _ hj) h),
          windingNumber_circlePath_of_mem_ball (mem_ball_self hr)]
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
        refine windingNumber_circlePath_of_notMem_closedBall hr.le fun h => ?_
        have := hsep j hj i hi fun h' => hbj (h' ▸ rfl)
        rw [mem_closedBall] at h
        linarith)
      (f := fun ζ => g ζ / Q ζ)
      ((hg.mono Set.inter_subset_right).div hQd.differentiableOn fun ζ hζ => hζ.1)
    rw [curveIntegral_circlePath] at key
    rw [key, sum_image fun a _ b _ h => Int.cast_injective h]
  -- Separating the pole at `z`: `1/(Q(ζ)(ζ - z)) = 1/(Q(z)(ζ - z)) - D_z Q(ζ)/(Q(z) Q(ζ))`.
  have hW : Differentiable ℂ (dslope Q z) := by
    rw [← differentiableOn_univ, differentiableOn_dslope Filter.univ_mem]
    exact hQd.differentiableOn
  have hsplitz : ∀ (c : ℂ) (R : ℝ), 0 ≤ R → sphere c R ⊆ closedBall 0 S →
      (∀ ζ ∈ sphere c R, (∀ j ∈ s, ζ ≠ (j : ℂ)) ∧ ζ ≠ z) →
      ∮ ζ in C(c, R), f ζ / Q ζ / (ζ - z) = (Q z)⁻¹ * (∮ ζ in C(c, R), f ζ / (ζ - z)) -
        (Q z)⁻¹ * ∮ ζ in C(c, R), f ζ * dslope Q z ζ / Q ζ := by
    intro c R hR hB h
    have i1 : CircleIntegrable (fun ζ => (Q z)⁻¹ * (f ζ / (ζ - z))) c R :=
      (continuousOn_const.mul ((hfB.continuousOn.mono hB).div
        (continuousOn_id.sub continuousOn_const) fun ζ hζ =>
          sub_ne_zero.2 (h ζ hζ).2)).circleIntegrable hR
    have i2 : CircleIntegrable (fun ζ => (Q z)⁻¹ * (f ζ * dslope Q z ζ / Q ζ)) c R :=
      (continuousOn_const.mul (((hfB.continuousOn.mono hB).mul hW.continuous.continuousOn).div
        hQd.continuous.continuousOn fun ζ hζ => hQne ζ (h ζ hζ).1)).circleIntegrable hR
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_const_mul,
      ← circleIntegral.integral_sub i1 i2]
    refine circleIntegral.integral_congr hR fun ζ hζ => ?_
    have h1 : ζ - z ≠ 0 := sub_ne_zero.2 (h ζ hζ).2
    have h2 := hQne ζ (h ζ hζ).1
    have hd := sub_smul_dslope Q z ζ
    rw [smul_eq_mul] at hd
    field_simp
    linear_combination (f ζ) * hd
  -- The integral over `Γ`.
  have hΓint : ∮ ζ in C(0, S), f ζ / Q ζ / (ζ - z) = (Q z)⁻¹ * (2 * π * I * f z) -
      (Q z)⁻¹ * ∑ j ∈ s, ∮ ζ in C(j, r), f ζ * dslope Q z ζ / Q ζ := by
    rw [hsplitz 0 S (Nat.cast_nonneg _) sphere_subset_closedBall hΓ,
      hdeform (g := fun ζ => f ζ * dslope Q z ζ) (hfU.mul hW.differentiableOn)]
    congr 2
    have h := hfB.circleIntegral_sub_inv_smul hzball
    rw [smul_eq_mul] at h
    rw [← h]
    exact circleIntegral.integral_congr (Nat.cast_nonneg _) fun ζ _ => by
      simp only [smul_eq_mul, div_eq_inv_mul]
  -- The integrals over the `Γ_j`.
  have hΓjint : ∀ j ∈ s, ∮ ζ in C(j, r), f ζ / Q ζ / (ζ - z) =
      -((Q z)⁻¹ * ∮ ζ in C(j, r), f ζ * dslope Q z ζ / Q ζ) := by
    intro j hj
    rw [hsplitz (j : ℂ) r hr.le (sphere_subset_closedBall.trans (hjB j hj)) fun ζ hζ =>
        ⟨hsph j hj ζ hζ, (hΓj j hj ζ (sphere_subset_closedBall hζ)).2⟩,
      hzero (F := fun ζ => f ζ / (ζ - z)) hr.le ((hfB.mono (hjB j hj)).div
        (differentiable_id.sub_const _).differentiableOn fun ζ hζ =>
          sub_ne_zero.2 (hΓj j hj ζ hζ).2)]
    ring
  -- On `Γ_j`, `f` may be replaced by its Taylor polynomial of degree `T - 1` at `j`.
  have hTay : ∀ j ∈ s, ∮ ζ in C(j, r), f ζ / Q ζ / (ζ - z) =
      ∑ l ∈ range (m + 1), iteratedDeriv l f j / l ! *
        ∮ ζ in C(j, r), (ζ - j) ^ l / Q ζ / (ζ - z) := by
    intro j hj
    obtain ⟨h, hh, hexp, -⟩ := exists_taylor_remainder_circleIntegral hUo
      (hBU (hjB j hj (mem_closedBall_self hr.le))) (fun x hx => hx) (m + 1)
    have hhd : DifferentiableOn ℂ h U := hh.differentiableOn
    have hQ'ne : ∀ ζ ∈ closedBall (j : ℂ) r, ∏ i ∈ s.erase j, (ζ - i) ^ (m + 1) ≠ 0 :=
      fun ζ hζ => prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (sub_ne_zero.2
        ((hΓj j hj ζ hζ).1 i (mem_of_mem_erase hi) (ne_of_mem_erase hi)))
    have hQ'd : Differentiable ℂ fun ζ : ℂ => ∏ i ∈ s.erase j, (ζ - i) ^ (m + 1) :=
      Differentiable.fun_finsetProd fun i _ => (differentiable_id.sub_const _).pow _
    have hzne : ∀ ζ ∈ closedBall (j : ℂ) r, ζ - z ≠ 0 := fun ζ hζ =>
      sub_ne_zero.2 (hΓj j hj ζ hζ).2
    have hpt : Set.EqOn (fun ζ => f ζ / Q ζ / (ζ - z))
        (fun ζ => (∑ l ∈ range (m + 1), iteratedDeriv l f j / l ! *
            ((ζ - j) ^ l / Q ζ / (ζ - z))) +
          h ζ / (∏ i ∈ s.erase j, (ζ - i) ^ (m + 1)) / (ζ - z)) (sphere (j : ℂ) r) := by
      intro ζ hζ
      have hζj : (ζ - j) ^ (m + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (hsph j hj ζ hζ j hj))
      have hQ'ζ := hQ'ne ζ (sphere_subset_closedBall hζ)
      have hζz := hzne ζ (sphere_subset_closedBall hζ)
      have hQs : Q ζ = (ζ - j) ^ (m + 1) * ∏ i ∈ s.erase j, (ζ - i) ^ (m + 1) :=
        (mul_prod_erase s (fun i : ℤ => (ζ - i) ^ (m + 1)) hj).symm
      simp only
      rw [hexp ζ (hBU (hjB j hj (sphere_subset_closedBall hζ))), add_div, add_div, sum_div, sum_div]
      congr 1
      · exact sum_congr rfl fun l _ => by ring
      · rw [hQs]
        field_simp
    have hcQ : ∀ u : ℂ → ℂ, Continuous u →
        ContinuousOn (fun ζ => u ζ / Q ζ / (ζ - z)) (sphere (j : ℂ) r) := fun u hu =>
      (hu.continuousOn.div hQd.continuous.continuousOn fun ζ hζ =>
        hQne ζ (hsph j hj ζ hζ)).div (continuousOn_id.sub continuousOn_const) fun ζ hζ =>
          hzne ζ (sphere_subset_closedBall hζ)
    have hterm : ∀ l ∈ range (m + 1), CircleIntegrable (fun ζ =>
        iteratedDeriv l f j / l ! * ((ζ - j) ^ l / Q ζ / (ζ - z))) j r := fun l _ =>
      (continuousOn_const.mul (hcQ _ ((continuous_id.sub continuous_const).pow l))).circleIntegrable
        hr.le
    have hsum : CircleIntegrable (fun ζ => ∑ l ∈ range (m + 1),
        iteratedDeriv l f j / l ! * ((ζ - j) ^ l / Q ζ / (ζ - z))) j r :=
      (continuousOn_finsetSum _ fun l _ => continuousOn_const.mul
        (hcQ _ ((continuous_id.sub continuous_const).pow l))).circleIntegrable hr.le
    have hrem : DifferentiableOn ℂ (fun ζ => h ζ /
        (∏ i ∈ s.erase j, (ζ - i) ^ (m + 1)) / (ζ - z)) (closedBall (j : ℂ) r) :=
      ((hhd.mono ((hjB j hj).trans hBU)).div hQ'd.differentiableOn hQ'ne).div
        (differentiable_id.sub_const _).differentiableOn hzne
    rw [circleIntegral.integral_congr hr.le hpt, circleIntegral.integral_add hsum
      (hrem.continuousOn.mono sphere_subset_closedBall |>.circleIntegrable hr.le),
      circleIntegral.integral_fun_sum hterm, hzero hr.le hrem, add_zero]
    exact sum_congr rfl fun l _ => circleIntegral.integral_const_mul _ _ _ _
  rw [hΓint, sum_congr rfl fun j hj => (hTay j hj).symm, sum_congr rfl hΓjint, sum_neg_distrib,
    ← mul_sum]
  have h2π := two_pi_I_ne_zero
  field_simp
  ring

end Complex
