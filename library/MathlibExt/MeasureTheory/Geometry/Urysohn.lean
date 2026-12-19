/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.Defs
import MathlibExt.NumberTheory.ReverseMinkowski.GaussianWeight
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import MathlibExt.MeasureTheory.Geometry.BrunnMinkowski
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Urysohn's inequality in Gaussian form

For a symmetric convex body `K` in an `n`-dimensional real inner product space, write
`h_K x = sup_{y ∈ K} ⟪y, x⟫` for its support function; this is the gauge of the polar body
`innerPolar K`. Urysohn's inequality says that the mean width of `K` is at least the mean width
of the Euclidean ball of the same volume. We prove it in the second-moment Gaussian form used by
Regev and Stephens-Davidowitz (not read; unverified):

`∫ h_K(x)² e^{-π‖x‖²} dx ≥ (n / (2π)) · (vol K / vol B)^{2/n}`,

where `B` is the closed unit ball (`urysohn_gaussian`).

The proof differentiates the Brunn–Minkowski inequality for `B + εK` at `ε = 0`. The volume of
`B + εK` is written as a Gaussian integral of its gauge, the gauge is bounded below through the
support function, and the derivative of the resulting Gaussian integral is controlled by
`∫ ‖x‖ h_K(x) e^{-‖x‖²} dx`; the Cauchy–Schwarz inequality then passes to the second moment.
We also prove the elementary Stirling-type bound `Γ(x + 1) > (x / e)^x`.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199
  (2024); arXiv:1611.05979v6, Section 4.1, Lemma 4.8 and its proof (not read; unverified).
* S. Artstein-Avidan, A. Giannopoulos, V. D. Milman, *Asymptotic Geometric Analysis, Part I*,
  AMS, 2015, Theorem 1.5.11 (Urysohn's inequality) (not read; unverified).
-/

@[expose] public section

open MeasureTheory Metric Module Real Set Filter Topology
open scoped RealInnerProductSpace Pointwise

open MathlibExt.GeometryOfNumbers (innerPolar convex_innerPolar ball_subset_innerPolar
  innerPolar_mem_nhds_zero integrable_exp_neg_mul_sq_norm)

set_option autoImplicit false

namespace Real

/-- **A Stirling-type lower bound for the Gamma function.** For every real $x > 0$, $(x / e)^x <
\Gamma(x + 1)$, where $\Gamma$ is Euler's Gamma function. -/
theorem rpow_div_exp_one_lt_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    (x / rexp 1) ^ x < Real.Gamma (x + 1) := by
  have hint : IntegrableOn (fun t : ℝ => rexp (-t) * t ^ x) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (s := x + 1) (by linarith)
  have hG : Real.Gamma (x + 1) = ∫ t in Ioi 0, rexp (-t) * t ^ x := by
    rw [Real.Gamma_eq_integral (by linarith)]; simp
  have hsplit : ∫ t in Ioi 0, rexp (-t) * t ^ x =
      (∫ t in Ioc 0 x, rexp (-t) * t ^ x) + ∫ t in Ioi x, rexp (-t) * t ^ x := by
    rw [← Ioc_union_Ioi_eq_Ioi hx.le]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx.le))
  have hpos : 0 < ∫ t in Ioc 0 x, rexp (-t) * t ^ x := by
    rw [← intervalIntegral.integral_of_le hx.le]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) hx
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2
        (hint.mono_set Ioc_subset_Ioi_self)
    · exact mul_pos (exp_pos _) (rpow_pos_of_pos ht.1 _)
  have hlow : x ^ x * rexp (-x) ≤ ∫ t in Ioi x, rexp (-t) * t ^ x := by
    have h1 : ∫ t in Ioi x, rexp (-t) * x ^ x = rexp (-x) * x ^ x := by
      rw [integral_mul_const, integral_exp_neg_Ioi]
    rw [mul_comm, ← h1]
    refine setIntegral_mono_on ((integrableOn_exp_neg_Ioi x).mul_const _)
      (hint.mono_set (Ioi_subset_Ioi hx.le)) measurableSet_Ioi (fun t ht => ?_)
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow hx.le (le_of_lt ht) hx.le) (exp_pos _).le
  have heq : (x / rexp 1) ^ x = x ^ x * rexp (-x) := by
    rw [div_rpow hx.le (exp_pos 1).le, exp_one_rpow, div_eq_mul_inv, exp_neg]
  rw [heq, hG, hsplit]
  linarith

end Real

namespace MathlibExt.ConvexGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The gauge of the polar body dominates the support function.** Let $E$ be a real inner product
space and $K \subseteq E$ a set whose polar body $K^\circ = \{ x : \langle y, x \rangle \le 1 \text{
for all } y \in K \}$ is a neighborhood of the origin, and let $g(x) = \inf \{ r > 0 : x \in r
K^\circ \}$ be the gauge of $K^\circ$. Then $\langle y, x \rangle \le g(x)$ for every $y \in K$ and
every $x \in E$. -/
theorem inner_le_gauge_innerPolar {K : Set E} (hK : innerPolar K ∈ 𝓝 (0 : E)) {y : E}
    (hy : y ∈ K) (x : E) : ⟪y, x⟫ ≤ gauge (innerPolar K) x := by
  rw [gauge_def]
  refine le_csInf (absorbent_nhds_zero hK).gauge_set_nonempty ?_
  rintro r ⟨hr, hx⟩
  have hr' : (0 : ℝ) < r := hr
  obtain ⟨z, hz, rfl⟩ := mem_smul_set.mp hx
  have h1 : ⟪y, z⟫ ≤ 1 := hz y hy
  rw [real_inner_smul_right]
  nlinarith

/-- **Upper bound for the gauge of the polar body.** Let $E$ be a real inner product space, $R > 0$,
and $K \subseteq E$ contained in the closed ball of radius $R$ about the origin. Let $g(x) = \inf \{
r > 0 : x \in r K^\circ \}$ be the gauge of the polar body $K^\circ = \{ x : \langle y, x \rangle
\le 1 \text{ for all } y \in K \}$. Then $g(x) \le R \lVert x \rVert$ for every $x \in E$. -/
theorem gauge_innerPolar_le {K : Set E} {R : ℝ} (hR : 0 < R) (hK : K ⊆ closedBall 0 R) (x : E) :
    gauge (innerPolar K) x ≤ R * ‖x‖ := by
  have := mul_gauge_le_norm (x := x) (ball_subset_innerPolar hR hK)
  rwa [inv_mul_le_iff₀ hR] at this

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **A Gaussian second moment is finite.** Let $E$ be a finite-dimensional real inner product space
with its standard Lebesgue measure (the unit cube of every orthonormal basis has volume $1$), and
let $b > 0$. Then $x \mapsto \lVert x \rVert^2 e^{-b \lVert x \rVert^2}$ is Lebesgue integrable on
$E$. -/
theorem integrable_sq_norm_mul_exp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E => ‖x‖ ^ 2 * rexp (-b * ‖x‖ ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq_norm (E := E) (half_pos hb)).const_mul (2 / b)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  set t := ‖x‖ ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 := add_one_le_exp (b * t / 2)
  have h2 : t ≤ 2 / b * rexp (b * t / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]; nlinarith [exp_pos (b * t / 2)]
  calc t * rexp (-b * t) ≤ 2 / b * rexp (b * t / 2) * rexp (-b * t) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = 2 / b * rexp (-(b / 2) * t) := by rw [mul_assoc, ← exp_add]; ring_nf

/-- The Brunn–Minkowski inequality in a finite-dimensional real inner product space, for real
volumes: `vol(A)^{1/n} + vol(B)^{1/n} ≤ vol(A + B)^{1/n}` for nonempty compact `A`, `B`. -/
private theorem brunnMinkowski_toReal (hn : 0 < finrank ℝ E) {A B : Set E}
    (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty) :
    (volume A).toReal ^ (finrank ℝ E : ℝ)⁻¹ + (volume B).toReal ^ (finrank ℝ E : ℝ)⁻¹ ≤
      (volume (A + B)).toReal ^ (finrank ℝ E : ℝ)⁻¹ := by
  let e := (stdOrthonormalBasis ℝ E).repr
  have hvol : ∀ S : Set E, IsCompact S → volume (e '' S) = volume S := by
    intro S hS
    rw [LinearIsometryEquiv.image_eq_preimage_symm]
    exact e.symm.measurePreserving.measure_preimage hS.isClosed.measurableSet.nullMeasurableSet
  have hbm := MathlibExt.MeasureTheory.Geometry.BrunnMinkowskiWanted.brunn_minkowski hn
    (hA.image e.continuous) (hAne.image _) (hB.image e.continuous) (hBne.image _)
  rw [← Set.image_add, hvol _ hA, hvol _ hB, hvol _ (hA.add hB)] at hbm
  simp only [ENNReal.rpow_eq_pow, one_div] at hbm
  have hfin : ∀ S : Set E, IsCompact S → volume S ^ (finrank ℝ E : ℝ)⁻¹ ≠ ⊤ := fun S hS =>
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hS.measure_lt_top.ne
  have := ENNReal.toReal_mono (hfin _ (hA.add hB)) hbm
  rwa [ENNReal.toReal_add (hfin _ hA) (hfin _ hB), ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow] at this

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The gauge of `B + εK` is at least `‖x‖² / (‖x‖ + ε h_K(x))`, where `h_K = gauge K°`. -/
private theorem sq_norm_div_le_gauge {K : Set E} (hK : innerPolar K ∈ 𝓝 (0 : E)) {ε : ℝ}
    (hε : 0 ≤ ε) (hC : closedBall (0 : E) 1 + ε • K ∈ 𝓝 (0 : E)) {x : E} (hx : x ≠ 0) :
    ‖x‖ ^ 2 / (‖x‖ + ε * gauge (innerPolar K) x) ≤ gauge (closedBall (0 : E) 1 + ε • K) x := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hden : 0 < ‖x‖ + ε * gauge (innerPolar K) x := by
    have := gauge_nonneg (s := innerPolar K) x; positivity
  rw [gauge_def (s := closedBall (0 : E) 1 + ε • K)]
  refine le_csInf (absorbent_nhds_zero hC).gauge_set_nonempty ?_
  rintro r ⟨hr, hxr⟩
  have hr' : (0 : ℝ) < r := hr
  obtain ⟨c, hc, hcx⟩ := mem_smul_set.mp hxr
  obtain ⟨b, hb, w, hw, rfl⟩ := mem_add.mp hc
  obtain ⟨k, hk, rfl⟩ := mem_smul_set.mp hw
  have hb' : ‖b‖ ≤ 1 := by simpa using hb
  have h1 : ⟪b, x⟫ ≤ ‖x‖ := by
    calc ⟪b, x⟫ ≤ ‖b‖ * ‖x‖ := real_inner_le_norm b x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hb' (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  have h2 : ⟪k, x⟫ ≤ gauge (innerPolar K) x := inner_le_gauge_innerPolar hK hk x
  have h3 : ⟪r • (b + ε • k), x⟫ = ‖x‖ ^ 2 := by rw [hcx, real_inner_self_eq_norm_sq]
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left] at h3
  have h4 : ⟪b, x⟫ + ε * ⟪k, x⟫ ≤ ‖x‖ + ε * gauge (innerPolar K) x := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hε]
  rw [div_le_iff₀ hden]
  calc ‖x‖ ^ 2 = r * (⟪b, x⟫ + ε * ⟪k, x⟫) := h3.symm
    _ ≤ r * (‖x‖ + ε * gauge (innerPolar K) x) := mul_le_mul_of_nonneg_left h4 hr'.le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise bound used to differentiate the Gaussian volume formula of `B + εK` at `ε = 0`. -/
private theorem exp_neg_sq_gauge_le {K : Set E} (hK : innerPolar K ∈ 𝓝 (0 : E)) {R : ℝ}
    (hR : 0 < R) (hKR : ∀ x, gauge (innerPolar K) x ≤ R * ‖x‖) {ε : ℝ} (hε : 0 < ε)
    (hC : closedBall (0 : E) 1 + ε • K ∈ 𝓝 (0 : E)) (x : E) :
    rexp (-gauge (closedBall (0 : E) 1 + ε • K) x ^ 2) ≤
      rexp (-‖x‖ ^ 2) + 2 * ε * (‖x‖ * gauge (innerPolar K) x *
        rexp (-((1 + ε * R) ^ 2)⁻¹ * ‖x‖ ^ 2)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [gauge_zero]
  have hφG := sq_norm_div_le_gauge hK hε.le hC hx
  have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hu : 0 ≤ gauge (innerPolar K) x := gauge_nonneg x
  have huR := hKR x
  generalize gauge (closedBall (0 : E) 1 + ε • K) x = G at hφG ⊢
  generalize gauge (innerPolar K) x = u at hφG hu huR ⊢
  generalize ‖x‖ = a at hφG ha huR ⊢
  have hd : 0 < a + ε * u := by positivity
  generalize hφ : a ^ 2 / (a + ε * u) = φ at hφG
  have hφ0 : 0 < φ := by rw [← hφ]; positivity
  have hkey : φ * (a + ε * u) = a ^ 2 := by rw [← hφ]; exact div_mul_cancel₀ _ hd.ne'
  have hεu : 0 ≤ ε * u := by positivity
  have hφa : φ ≤ a := by nlinarith
  have h1 : a - φ ≤ ε * u := by
    have : a * (a - φ) ≤ a * (ε * u) := by nlinarith [mul_le_mul_of_nonneg_right hφa hεu]
    exact le_of_mul_le_mul_left this ha
  have hdiff : a ^ 2 - φ ^ 2 ≤ 2 * ε * (a * u) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ a + φ),
      mul_le_mul_of_nonneg_left hφa hεu]
  have hφlow : a / (1 + ε * R) ≤ φ := by
    rw [← hφ, div_le_div_iff₀ (by positivity) hd]
    nlinarith [mul_le_mul_of_nonneg_left huR (by positivity : 0 ≤ ε * a)]
  have hexp1 : rexp (-G ^ 2) ≤ rexp (-φ ^ 2) := exp_le_exp.2 (by nlinarith)
  have hexp2 : rexp (-φ ^ 2) ≤ rexp (-a ^ 2) + (a ^ 2 - φ ^ 2) * rexp (-φ ^ 2) := by
    have h := add_one_le_exp (φ ^ 2 - a ^ 2)
    have h' : rexp (-a ^ 2) = rexp (-φ ^ 2) * rexp (φ ^ 2 - a ^ 2) := by
      rw [← exp_add]; ring_nf
    rw [h']
    nlinarith [exp_pos (-φ ^ 2)]
  have hexp3 : rexp (-φ ^ 2) ≤ rexp (-((1 + ε * R) ^ 2)⁻¹ * a ^ 2) := by
    apply exp_le_exp.2
    have h := pow_le_pow_left₀ (by positivity) hφlow 2
    rw [div_pow, div_eq_inv_mul] at h
    linarith
  have := mul_le_mul hdiff hexp3 (exp_pos _).le (by positivity)
  calc rexp (-G ^ 2) ≤ rexp (-a ^ 2) + (a ^ 2 - φ ^ 2) * rexp (-φ ^ 2) := hexp1.trans hexp2
    _ ≤ rexp (-a ^ 2) + 2 * ε * (a * u) * rexp (-((1 + ε * R) ^ 2)⁻¹ * a ^ 2) := by linarith
    _ = _ := by ring

/-- One step of the differentiation of the Brunn–Minkowski inequality: for a symmetric convex
body `K ⊆ closedBall 0 R` and `ε > 0`,
`Γ(n/2+1) (vol(B)^{1/n} + ε vol(K)^{1/n})^n ≤ ∫ e^{-‖x‖²} + 2ε(1+εR)^{n+2} ∫ ‖x‖ h_K(x) e^{-‖x‖²}`.
-/
private theorem urysohn_step (K : Set E) (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (hsymm : ∀ x ∈ K, -x ∈ K) (h0K : (0 : E) ∈ K) (hn : 0 < finrank ℝ E) {R : ℝ} (hR : 0 < R)
    (hKR : K ⊆ closedBall 0 R) {ε : ℝ} (hε : 0 < ε) :
    Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1) *
        ((volume (closedBall (0 : E) 1)).toReal ^ (finrank ℝ E : ℝ)⁻¹ +
          ε * (volume K).toReal ^ (finrank ℝ E : ℝ)⁻¹) ^ finrank ℝ E ≤
      (∫ x : E, rexp (-‖x‖ ^ 2)) + 2 * ε * ((1 + ε * R) ^ (finrank ℝ E + 2) *
        ∫ x : E, ‖x‖ * gauge (innerPolar K) x * rexp (-‖x‖ ^ 2)) := by
  have hP : innerPolar K ∈ 𝓝 (0 : E) := innerPolar_mem_nhds_zero hR hKR
  have hcont : Continuous (gauge (innerPolar K)) := continuous_gauge (convex_innerPolar K) hP
  have hh0 : ∀ x, 0 ≤ gauge (innerPolar K) x := fun x => gauge_nonneg x
  have hhR : ∀ x, gauge (innerPolar K) x ≤ R * ‖x‖ := gauge_innerPolar_le hR hKR
  have hΓ : 0 < Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hCc : IsCompact (closedBall (0 : E) 1 + ε • K) :=
    (isCompact_closedBall 0 1).add (hcomp.smul ε)
  have hCconv : Convex ℝ (closedBall (0 : E) 1 + ε • K) :=
    (convex_closedBall 0 1).add (hconv.smul ε)
  have hC0 : closedBall (0 : E) 1 + ε • K ∈ 𝓝 (0 : E) :=
    mem_of_superset (closedBall_mem_nhds 0 one_pos) (subset_add_left _ (zero_mem_smul_set h0K))
  have hCsymm : ∀ x ∈ closedBall (0 : E) 1 + ε • K, -x ∈ closedBall (0 : E) 1 + ε • K := by
    intro x hx
    obtain ⟨b, hb, w, hw, rfl⟩ := mem_add.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_smul_set.mp hw
    rw [neg_add, ← smul_neg]
    exact add_mem_add (by simpa using hb) (smul_mem_smul_set (hsymm k hk))
  have h4 : ∀ {x : E}, gauge (closedBall (0 : E) 1 + ε • K) x = 0 → x = 0 := by
    intro x hx
    by_contra hne
    have h1 := sq_norm_div_le_gauge hP hε.le hC0 hne
    have h2 : 0 < ‖x‖ ^ 2 / (‖x‖ + ε * gauge (innerPolar K) x) := by
      have := norm_pos_iff.2 hne; have := hh0 x; positivity
    linarith
  have h5 : ∀ (r : ℝ) (x : E), gauge (closedBall (0 : E) 1 + ε • K) (r • x) ≤
      |r| * gauge (closedBall (0 : E) 1 + ε • K) x := by
    intro r x
    rcases le_or_gt 0 r with hr | hr
    · rw [gauge_smul_of_nonneg hr, abs_of_nonneg hr, smul_eq_mul]
    · rw [← neg_smul_neg, gauge_smul_of_nonneg (neg_nonneg.2 hr.le), gauge_neg hCsymm,
        abs_of_neg hr, smul_eq_mul]
  have hform := measure_lt_one_eq_integral_div_gamma (volume : Measure E)
    (g := gauge (closedBall (0 : E) 1 + ε • K)) gauge_zero (gauge_neg hCsymm)
    (gauge_add_le hCconv (absorbent_nhds_zero hC0)) h4 h5 two_pos
  simp only [Real.rpow_two] at hform
  rw [setOfPred_gauge_lt_one_eq_interior hCconv hC0] at hform
  have hvolC : volume (closedBall (0 : E) 1 + ε • K) ≤
      volume (interior (closedBall (0 : E) 1 + ε • K)) := by
    calc volume (closedBall (0 : E) 1 + ε • K)
        ≤ volume (interior (closedBall (0 : E) 1 + ε • K) ∪
            frontier (closedBall (0 : E) 1 + ε • K)) :=
          measure_mono (subset_closure.trans (closure_eq_interior_union_frontier _).subset)
      _ ≤ volume (interior (closedBall (0 : E) 1 + ε • K)) +
            volume (frontier (closedBall (0 : E) 1 + ε • K)) := measure_union_le _ _
      _ = volume (interior (closedBall (0 : E) 1 + ε • K)) := by
          rw [hCconv.addHaar_frontier volume, add_zero]
  rw [hform] at hvolC
  have hGC := ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (integral_nonneg fun _ => (exp_pos _).le) hΓ.le) hvolC
  rw [le_div_iff₀ hΓ] at hGC
  -- Brunn–Minkowski
  have hbm := brunnMinkowski_toReal hn (isCompact_closedBall (0 : E) 1)
    ⟨0, mem_closedBall_self zero_le_one⟩ (hcomp.smul ε) ⟨0, zero_mem_smul_set h0K⟩
  have hεK : (volume (ε • K)).toReal ^ (finrank ℝ E : ℝ)⁻¹ =
      ε * (volume K).toReal ^ (finrank ℝ E : ℝ)⁻¹ := by
    rw [Measure.addHaar_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_nonneg (pow_nonneg hε.le _), Real.mul_rpow (pow_nonneg hε.le _) ENNReal.toReal_nonneg,
      Real.pow_rpow_inv_natCast hε.le hn.ne']
  rw [hεK] at hbm
  have hpow : ((volume (closedBall (0 : E) 1)).toReal ^ (finrank ℝ E : ℝ)⁻¹ +
      ε * (volume K).toReal ^ (finrank ℝ E : ℝ)⁻¹) ^ finrank ℝ E ≤
      (volume (closedBall (0 : E) 1 + ε • K)).toReal := by
    calc _ ≤ ((volume (closedBall (0 : E) 1 + ε • K)).toReal ^ (finrank ℝ E : ℝ)⁻¹) ^
          finrank ℝ E := pow_le_pow_left₀ (by positivity) hbm _
      _ = _ := Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hn.ne'
  -- integrability
  have hZint : Integrable (fun x : E => rexp (-‖x‖ ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq_norm (E := E) one_pos
  set c := 1 + ε * R with hc
  have hc0 : 0 < c := by positivity
  have hiI : Integrable fun x : E =>
      ‖x‖ * gauge (innerPolar K) x * rexp (-(c ^ 2)⁻¹ * ‖x‖ ^ 2) := by
    refine ((integrable_sq_norm_mul_exp_neg_mul_sq_norm (E := E)
      (inv_pos.2 (pow_pos hc0 2))).const_mul R).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by have := hh0 x; positivity)]
    have := hhR x
    calc ‖x‖ * gauge (innerPolar K) x * rexp (-(c ^ 2)⁻¹ * ‖x‖ ^ 2)
        ≤ ‖x‖ * (R * ‖x‖) * rexp (-(c ^ 2)⁻¹ * ‖x‖ ^ 2) := by gcongr
      _ = R * (‖x‖ ^ 2 * rexp (-(c ^ 2)⁻¹ * ‖x‖ ^ 2)) := by ring
  -- scaling of the first-moment integral
  have hscale : ∫ x : E, ‖x‖ * gauge (innerPolar K) x * rexp (-(c ^ 2)⁻¹ * ‖x‖ ^ 2) =
      c ^ (finrank ℝ E + 2) * ∫ x : E, ‖x‖ * gauge (innerPolar K) x * rexp (-‖x‖ ^ 2) := by
    have hfun : (fun x : E => ‖x‖ * gauge (innerPolar K) x * rexp (-(c ^ 2)⁻¹ * ‖x‖ ^ 2)) =
        fun x => c ^ 2 * (‖c⁻¹ • x‖ * gauge (innerPolar K) (c⁻¹ • x) *
          rexp (-‖c⁻¹ • x‖ ^ 2)) := by
      funext x
      rw [norm_smul, gauge_smul_of_nonneg (inv_nonneg.2 hc0.le), smul_eq_mul,
        Real.norm_of_nonneg (inv_nonneg.2 hc0.le)]
      have he : -(c ^ 2)⁻¹ * ‖x‖ ^ 2 = -(c⁻¹ * ‖x‖) ^ 2 := by
        rw [mul_pow, inv_pow, neg_mul]
      rw [he]
      have hc2 : c ^ 2 * c⁻¹ * c⁻¹ = 1 := by field_simp
      calc ‖x‖ * gauge (innerPolar K) x * rexp (-(c⁻¹ * ‖x‖) ^ 2)
          = (c ^ 2 * c⁻¹ * c⁻¹) * (‖x‖ * gauge (innerPolar K) x * rexp (-(c⁻¹ * ‖x‖) ^ 2)) := by
            rw [hc2, one_mul]
        _ = _ := by ring
    have h1 := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure E))
      (fun y : E => ‖y‖ * gauge (innerPolar K) y * rexp (-‖y‖ ^ 2)) hc0.le
    rw [hfun, integral_const_mul, h1, smul_eq_mul]
    ring
  have hbound : ∫ x : E, rexp (-gauge (closedBall (0 : E) 1 + ε • K) x ^ 2) ≤
      (∫ x : E, rexp (-‖x‖ ^ 2)) + 2 * ε * ((1 + ε * R) ^ (finrank ℝ E + 2) *
        ∫ x : E, ‖x‖ * gauge (innerPolar K) x * rexp (-‖x‖ ^ 2)) := by
    rw [← hc, ← hscale, ← integral_const_mul, ← integral_add hZint (hiI.const_mul _)]
    exact integral_mono_of_nonneg (ae_of_all _ fun x => (exp_pos _).le)
      (hZint.add (hiI.const_mul _))
      (ae_of_all _ fun x => exp_neg_sq_gauge_le hP hR hhR hε hC0 x)
  calc _ ≤ Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1) *
        (volume (closedBall (0 : E) 1 + ε • K)).toReal := mul_le_mul_of_nonneg_left hpow hΓ.le
    _ ≤ _ := by rw [mul_comm]; exact hGC
    _ ≤ _ := hbound

/-- **Urysohn's inequality, in a first-moment Gaussian form.** Let $E$ be a real inner product space
of finite dimension $n \ge 1$, with its standard Lebesgue measure (the unit cube of every
orthonormal basis has volume $1$), let $K \subseteq E$ be compact, convex, symmetric about the
origin ($-x \in K$ whenever $x \in K$), with the origin in its interior, and let $B$ be the closed
unit ball. Let $h(x) = \inf \{ r > 0 : x \in r K^\circ \}$ be the gauge of the polar body $K^\circ =
\{ x : \langle y, x \rangle \le 1 \text{ for all } y \in K \}$; for such $K$ it is the support
function $h(x) = \max_{y \in K} \langle y, x \rangle$. Then $\frac{n}{2} \pi^{n/2} \bigl(
\mathrm{vol}(K) / \mathrm{vol}(B) \bigr)^{1/n} \le \int_E \lVert x \rVert \, h(x) \, e^{-\lVert x
\rVert^2} \, dx$. -/
theorem urysohn_first_moment (K : Set E) (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (hsymm : ∀ x ∈ K, -x ∈ K) (h0 : (0 : E) ∈ interior K) (hn : 0 < finrank ℝ E) :
    (finrank ℝ E : ℝ) / 2 * √π ^ finrank ℝ E *
        ((volume K).toReal / (volume (closedBall (0 : E) 1)).toReal) ^ (finrank ℝ E : ℝ)⁻¹ ≤
      ∫ x, ‖x‖ * gauge (innerPolar K) x * rexp (-‖x‖ ^ 2) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have h0K : (0 : E) ∈ K := interior_subset h0
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall (0 : E)
  have hR : (0 : ℝ) < max R₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKR : K ⊆ closedBall 0 (max R₀ 1) :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  generalize max R₀ 1 = R at hR hKR
  have hn' : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 hn
  have hΓ : 0 < Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  -- the Gaussian integral and the volume of the ball
  have hZ : ∫ x : E, rexp (-‖x‖ ^ 2) = √π ^ finrank ℝ E := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) one_pos
    simp only [neg_mul, one_mul, div_one] at h
    rw [h, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le]
    ring_nf
  have hv : (volume (closedBall (0 : E) 1)).toReal =
      √π ^ finrank ℝ E / Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1) := by
    rw [InnerProductSpace.volume_closedBall]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    exact ENNReal.toReal_ofReal (div_nonneg (by positivity) hΓ.le)
  have hv0 : 0 < (volume (closedBall (0 : E) 1)).toReal := by rw [hv]; positivity
  have hV0 : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
  rw [Real.div_rpow hV0 hv0.le]
  generalize hβ : (volume (closedBall (0 : E) 1)).toReal ^ (finrank ℝ E : ℝ)⁻¹ = β
  generalize hκ : (volume K).toReal ^ (finrank ℝ E : ℝ)⁻¹ = κ
  have hβ0 : 0 < β := by rw [← hβ]; exact rpow_pos_of_pos hv0 _
  have hκ0 : 0 ≤ κ := by rw [← hκ]; exact rpow_nonneg hV0 _
  have hZβ : √π ^ finrank ℝ E = Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1) * β ^ finrank ℝ E := by
    rw [← hβ, Real.rpow_inv_natCast_pow hv0.le hn.ne', hv]
    field_simp
  -- the differentiated Brunn–Minkowski inequality
  have hU : ∀ ε : ℝ, 0 < ε → (finrank ℝ E : ℝ) * √π ^ finrank ℝ E * κ ≤
      2 * β * ((1 + ε * R) ^ (finrank ℝ E + 2) *
        ∫ x : E, ‖x‖ * gauge (innerPolar K) x * rexp (-‖x‖ ^ 2)) := by
    intro ε hε
    have hstep := urysohn_step K hconv hcomp hsymm h0K hn hR hKR hε
    rw [hβ, hκ, hZ] at hstep
    have hbern : β ^ finrank ℝ E * (1 + (finrank ℝ E : ℝ) * (ε * κ / β)) ≤
        (β + ε * κ) ^ finrank ℝ E := by
      have h := one_add_mul_le_pow (a := ε * κ / β)
        (by have : 0 ≤ ε * κ / β := by positivity
            linarith) (finrank ℝ E)
      calc β ^ finrank ℝ E * (1 + (finrank ℝ E : ℝ) * (ε * κ / β))
          ≤ β ^ finrank ℝ E * (1 + ε * κ / β) ^ finrank ℝ E :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = (β + ε * κ) ^ finrank ℝ E := by
            rw [← mul_pow]; congr 1; field_simp
    have key := (mul_le_mul_of_nonneg_left hbern hΓ.le).trans hstep
    have e : Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1) *
        (β ^ finrank ℝ E * (1 + (finrank ℝ E : ℝ) * (ε * κ / β))) =
        √π ^ finrank ℝ E + ε * ((finrank ℝ E : ℝ) * √π ^ finrank ℝ E * κ) / β := by
      rw [hZβ]; field_simp
    rw [e] at key
    have h2 : ε * ((finrank ℝ E : ℝ) * √π ^ finrank ℝ E * κ) / β ≤
        2 * ε * ((1 + ε * R) ^ (finrank ℝ E + 2) *
          ∫ x : E, ‖x‖ * gauge (innerPolar K) x * rexp (-‖x‖ ^ 2)) := by linarith
    rw [div_le_iff₀ hβ0] at h2
    have h3 : ε * ((finrank ℝ E : ℝ) * √π ^ finrank ℝ E * κ) ≤
        ε * (2 * β * ((1 + ε * R) ^ (finrank ℝ E + 2) *
          ∫ x : E, ‖x‖ * gauge (innerPolar K) x * rexp (-‖x‖ ^ 2))) := by linarith
    exact le_of_mul_le_mul_left h3 hε
  generalize hI : ∫ x : E, ‖x‖ * gauge (innerPolar K) x * rexp (-‖x‖ ^ 2) = I₁ at hU ⊢
  have hlim : Tendsto (fun ε : ℝ => 2 * β * ((1 + ε * R) ^ (finrank ℝ E + 2) * I₁))
      (𝓝[>] 0) (𝓝 (2 * β * ((1 + 0 * R) ^ (finrank ℝ E + 2) * I₁))) :=
    ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds)
  simp only [zero_mul, add_zero, one_pow, one_mul] at hlim
  have hU0 := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hU ε hε)
  rw [mul_div_assoc', div_le_iff₀ hβ0]
  linarith

/-- **Urysohn's inequality, in a second-moment Gaussian form.** Let $E$ be a real inner product
space of finite dimension $n \ge 1$, with its standard Lebesgue measure (the unit cube of every
orthonormal basis has volume $1$), let $K \subseteq E$ be compact, convex, symmetric about the
origin ($-x \in K$ whenever $x \in K$), with the origin in its interior, and let $B$ be the closed
unit ball. Let $h(x) = \inf \{ r > 0 : x \in r K^\circ \}$ be the gauge of the polar body $K^\circ =
\{ x : \langle y, x \rangle \le 1 \text{ for all } y \in K \}$; for such $K$ it is the support
function $h(x) = \max_{y \in K} \langle y, x \rangle$. Then $\frac{n}{2 \pi} \bigl( \mathrm{vol}(K)
/ \mathrm{vol}(B) \bigr)^{2/n} \le \int_E h(x)^2 e^{-\pi \lVert x \rVert^2} \, dx$. Urysohn's
inequality compares the mean width of $K$ with that of the Euclidean ball of the same volume.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 4.1, Lemma 4.8, whose first inequality, for the identity
map, is the case $\mathrm{vol}(K) = 1$ of this statement (not read; unverified). -/
theorem urysohn_gaussian (K : Set E) (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (hsymm : ∀ x ∈ K, -x ∈ K) (h0 : (0 : E) ∈ interior K) (hn : 0 < finrank ℝ E) :
    (finrank ℝ E : ℝ) / (2 * π) *
        ((volume K).toReal / (volume (closedBall (0 : E) 1)).toReal) ^ (2 / (finrank ℝ E : ℝ)) ≤
      ∫ x, gauge (innerPolar K) x ^ 2 * rexp (-π * ‖x‖ ^ 2) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have h0K : (0 : E) ∈ K := interior_subset h0
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall (0 : E)
  have hR : (0 : ℝ) < max R₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKR : K ⊆ closedBall 0 (max R₀ 1) :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  generalize max R₀ 1 = R at hR hKR
  have hP : innerPolar K ∈ 𝓝 (0 : E) := innerPolar_mem_nhds_zero hR hKR
  have hcont : Continuous (gauge (innerPolar K)) := continuous_gauge (convex_innerPolar K) hP
  have hh0 : ∀ x, 0 ≤ gauge (innerPolar K) x := fun x => gauge_nonneg x
  have hhR : ∀ x, gauge (innerPolar K) x ≤ R * ‖x‖ := gauge_innerPolar_le hR hKR
  have hn' : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 hn
  have hΓ : 0 < Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  -- the Gaussian integral and the volume of the ball
  have hZ : ∫ x : E, rexp (-‖x‖ ^ 2) = √π ^ finrank ℝ E := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) one_pos
    simp only [neg_mul, one_mul, div_one] at h
    rw [h, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le]
    ring_nf
  have hv : (volume (closedBall (0 : E) 1)).toReal =
      √π ^ finrank ℝ E / Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1) := by
    rw [InnerProductSpace.volume_closedBall]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    exact ENNReal.toReal_ofReal (div_nonneg (by positivity) hΓ.le)
  have hv0 : 0 < (volume (closedBall (0 : E) 1)).toReal := by rw [hv]; positivity
  have hV0 : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
  have hFM := urysohn_first_moment K hconv hcomp hsymm h0 hn
  rw [Real.div_rpow hV0 hv0.le] at hFM
  generalize hβ : (volume (closedBall (0 : E) 1)).toReal ^ (finrank ℝ E : ℝ)⁻¹ = β at hFM
  generalize hκ : (volume K).toReal ^ (finrank ℝ E : ℝ)⁻¹ = κ at hFM
  have hβ0 : 0 < β := by rw [← hβ]; exact rpow_pos_of_pos hv0 _
  have hκ0 : 0 ≤ κ := by rw [← hκ]; exact rpow_nonneg hV0 _
  have hratio : ((volume K).toReal / (volume (closedBall (0 : E) 1)).toReal) ^
      (2 / (finrank ℝ E : ℝ)) = (κ / β) ^ 2 := by
    rw [← hκ, ← hβ, ← Real.div_rpow hV0 hv0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg hV0 hv0.le)]
    congr 1
    push_cast
    ring
  rw [hratio]
  -- integrability
  have hiM : Integrable fun x : E => ‖x‖ ^ 2 * rexp (-‖x‖ ^ 2) := by
    simpa using integrable_sq_norm_mul_exp_neg_mul_sq_norm (E := E) one_pos
  have hiI : Integrable fun x : E => ‖x‖ * gauge (innerPolar K) x * rexp (-‖x‖ ^ 2) := by
    refine (hiM.const_mul R).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by have := hh0 x; positivity)]
    have := hhR x
    calc ‖x‖ * gauge (innerPolar K) x * rexp (-‖x‖ ^ 2)
        ≤ ‖x‖ * (R * ‖x‖) * rexp (-‖x‖ ^ 2) := by gcongr
      _ = R * (‖x‖ ^ 2 * rexp (-‖x‖ ^ 2)) := by ring
  have hiH : Integrable fun x : E => gauge (innerPolar K) x ^ 2 * rexp (-‖x‖ ^ 2) := by
    refine (hiM.const_mul (R ^ 2)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have := pow_le_pow_left₀ (hh0 x) (hhR x) 2
    calc gauge (innerPolar K) x ^ 2 * rexp (-‖x‖ ^ 2)
        ≤ (R * ‖x‖) ^ 2 * rexp (-‖x‖ ^ 2) := by gcongr
      _ = R ^ 2 * (‖x‖ ^ 2 * rexp (-‖x‖ ^ 2)) := by ring
  -- second moment of the Gaussian
  have hM : ∫ x : E, ‖x‖ ^ 2 * rexp (-‖x‖ ^ 2) =
      (finrank ℝ E : ℝ) / 2 * √π ^ finrank ℝ E := by
    rw [← hZ]
    have hMf := integral_fun_norm_addHaar (volume : Measure E)
      (fun y : ℝ => y ^ 2 * rexp (-y ^ 2))
    have hZf := integral_fun_norm_addHaar (volume : Measure E) (fun y : ℝ => rexp (-y ^ 2))
    have e1 : ∀ y : ℝ, y ^ (finrank ℝ E - 1) • (y ^ 2 * rexp (-y ^ 2)) =
        y ^ ((finrank ℝ E : ℝ) + 1) * rexp (-y ^ (2 : ℝ)) := by
      intro y
      rw [smul_eq_mul, Real.rpow_two,
        show ((finrank ℝ E : ℝ) + 1) = ((finrank ℝ E + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, ← mul_assoc, ← pow_add,
        show finrank ℝ E - 1 + 2 = finrank ℝ E + 1 by omega]
    have e0 : ∀ y : ℝ, y ^ (finrank ℝ E - 1) • rexp (-y ^ 2) =
        y ^ ((finrank ℝ E : ℝ) - 1) * rexp (-y ^ (2 : ℝ)) := by
      intro y
      rw [smul_eq_mul, Real.rpow_two,
        show ((finrank ℝ E : ℝ) - 1) = ((finrank ℝ E - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hn.ne')]; simp,
        Real.rpow_natCast]
    simp_rw [e1] at hMf
    simp_rw [e0] at hZf
    rw [integral_rpow_mul_exp_neg_rpow two_pos (by linarith)] at hMf
    rw [integral_rpow_mul_exp_neg_rpow two_pos (by linarith)] at hZf
    have hG2 : Real.Gamma (((finrank ℝ E : ℝ) + 1 + 1) / 2) =
        (finrank ℝ E : ℝ) / 2 * Real.Gamma (((finrank ℝ E : ℝ) - 1 + 1) / 2) := by
      rw [show ((finrank ℝ E : ℝ) + 1 + 1) / 2 = ((finrank ℝ E : ℝ) - 1 + 1) / 2 + 1 by ring,
        Real.Gamma_add_one (by rw [sub_add_cancel]; positivity)]
      congr 1
      ring
    rw [hMf, hZf, hG2]
    simp only [nsmul_eq_mul, smul_eq_mul]
    ring
  -- rescaling the target integral
  have hJ : ∫ x : E, gauge (innerPolar K) x ^ 2 * rexp (-‖x‖ ^ 2) =
      π * √π ^ finrank ℝ E * ∫ x : E, gauge (innerPolar K) x ^ 2 * rexp (-π * ‖x‖ ^ 2) := by
    have h1 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
      (fun y : E => gauge (innerPolar K) y ^ 2 * rexp (-‖y‖ ^ 2)) (√π)
      (hR := Real.sqrt_nonneg π)
    have hfun : (fun x : E => gauge (innerPolar K) (√π • x) ^ 2 * rexp (-‖√π • x‖ ^ 2)) =
        fun x => π * (gauge (innerPolar K) x ^ 2 * rexp (-π * ‖x‖ ^ 2)) := by
      funext x
      rw [gauge_smul_of_nonneg (Real.sqrt_nonneg π), smul_eq_mul, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg π), mul_pow, mul_pow, Real.sq_sqrt pi_pos.le]
      ring_nf
    rw [hfun, integral_const_mul, smul_eq_mul] at h1
    have hs : 0 < √π ^ finrank ℝ E := by positivity
    calc ∫ x : E, gauge (innerPolar K) x ^ 2 * rexp (-‖x‖ ^ 2)
        = √π ^ finrank ℝ E * ((√π ^ finrank ℝ E)⁻¹ *
            ∫ x : E, gauge (innerPolar K) x ^ 2 * rexp (-‖x‖ ^ 2)) :=
          (mul_inv_cancel_left₀ hs.ne' _).symm
      _ = _ := by rw [← h1]; ring
  generalize hI : ∫ x : E, ‖x‖ * gauge (innerPolar K) x * rexp (-‖x‖ ^ 2) = I₁ at hFM
  have hU0 : (finrank ℝ E : ℝ) * √π ^ finrank ℝ E * κ ≤ 2 * β * I₁ := by
    rw [mul_div_assoc', div_le_iff₀ hβ0] at hFM
    linarith
  -- Cauchy–Schwarz through AM-GM
  have hCS : ∀ l : ℝ, 0 < l → I₁ ≤ (l * ∫ x : E, ‖x‖ ^ 2 * rexp (-‖x‖ ^ 2)) / 2 +
      (l⁻¹ * ∫ x : E, gauge (innerPolar K) x ^ 2 * rexp (-‖x‖ ^ 2)) / 2 := by
    intro l hl
    have hpt : ∀ x : E, ‖x‖ * gauge (innerPolar K) x * rexp (-‖x‖ ^ 2) ≤
        (l * (‖x‖ ^ 2 * rexp (-‖x‖ ^ 2))) / 2 +
          (l⁻¹ * (gauge (innerPolar K) x ^ 2 * rexp (-‖x‖ ^ 2))) / 2 := by
      intro x
      have he := (exp_pos (-‖x‖ ^ 2)).le
      have hl2 : l * (2 * (‖x‖ * gauge (innerPolar K) x)) ≤
          l * (l * ‖x‖ ^ 2 + l⁻¹ * gauge (innerPolar K) x ^ 2) := by
        rw [mul_add, ← mul_assoc l l⁻¹, mul_inv_cancel₀ hl.ne', one_mul]
        nlinarith [sq_nonneg (l * ‖x‖ - gauge (innerPolar K) x)]
      have hkey := le_of_mul_le_mul_left hl2 hl
      have := mul_le_mul_of_nonneg_right hkey he
      linarith
    rw [← hI, ← integral_const_mul, ← integral_const_mul, ← integral_div, ← integral_div,
      ← integral_add ((hiM.const_mul l).div_const 2) ((hiH.const_mul _).div_const 2)]
    exact integral_mono hiI (((hiM.const_mul l).div_const 2).add ((hiH.const_mul _).div_const 2))
      hpt
  rw [hM, hJ] at hCS
  generalize hJJ : ∫ x : E, gauge (innerPolar K) x ^ 2 * rexp (-π * ‖x‖ ^ 2) = J at hCS
  have hJ0 : 0 ≤ J := by rw [← hJJ]; exact integral_nonneg fun x => by positivity
  rcases eq_or_lt_of_le hκ0 with hκz | hκp
  · rw [← hκz]; simpa using hJ0
  have hZ0 : 0 < √π ^ finrank ℝ E := by positivity
  have hI0 : 0 < I₁ := by
    have : 0 < (finrank ℝ E : ℝ) * √π ^ finrank ℝ E * κ := by positivity
    nlinarith
  have hM0 : 0 < (finrank ℝ E : ℝ) / 2 * √π ^ finrank ℝ E := by positivity
  have hcs := hCS (I₁ / ((finrank ℝ E : ℝ) / 2 * √π ^ finrank ℝ E)) (div_pos hI0 hM0)
  rw [div_mul_cancel₀ _ hM0.ne', inv_div] at hcs
  have hcs2 : I₁ ^ 2 ≤ (finrank ℝ E : ℝ) / 2 * √π ^ finrank ℝ E *
      (π * √π ^ finrank ℝ E * J) := by
    have h1 : I₁ ≤ (finrank ℝ E : ℝ) / 2 * √π ^ finrank ℝ E / I₁ *
        (π * √π ^ finrank ℝ E * J) := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hI0] at h1
    nlinarith
  have hsq := pow_le_pow_left₀ (by positivity) hU0 2
  rw [show (finrank ℝ E : ℝ) / (2 * π) * (κ / β) ^ 2 =
      ((finrank ℝ E : ℝ) * √π ^ finrank ℝ E * κ) ^ 2 /
        (2 * π * (finrank ℝ E : ℝ) * (√π ^ finrank ℝ E) ^ 2 * β ^ 2) by
      field_simp]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hcs2 (by positivity : (0 : ℝ) ≤ 4 * β ^ 2)]

end MathlibExt.ConvexGeometry
