/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HenonWanderingDomain.Geometry
public import Mathlib.Algebra.Polynomial.Derivative
import MathlibExt.Analysis.Approximation.CkPolynomialApproximation
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomials close to prescribed functions on the cells

There is a family of real polynomials with sixteen parameters (`exists_isFamily`) which are, up to
perturbations in the sense of `IsPerturbation`, affine on the cells of the branches and quadratic
near the critical points. The parameters are the changes of the critical values.
-/

public section

open Filter Topology Polynomial
open scoped ContDiff

namespace MathlibExt.Dynamics.HenonWanderingDomain

-- A smooth function with prescribed germs along finitely many pairwise disjoint closed sets.
private theorem exists_smooth_selection {I : Type*} [Finite I] {K : I → Set ℝ}
    (hK : ∀ i, IsClosed (K i)) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) {g : I → ℝ → ℝ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ i, ∀ᶠ z in 𝓝ˢ (K i), f z = g i z := by
  classical
  have := Fintype.ofFinite I
  have h1 : ∀ i, ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ᶠ z in 𝓝ˢ (⋃ j ∈ {j | j ≠ i}, K j), χ z = 0) ∧
      ∀ᶠ z in 𝓝ˢ (K i), χ z = 1 := by
    intro i
    have hcl : IsClosed (⋃ j ∈ {j | j ≠ i}, K j) :=
      (Set.toFinite _).isClosed_biUnion fun j _ => hK j
    have hdis : Disjoint (⋃ j ∈ {j | j ≠ i}, K j) (K i) := by
      rw [Set.disjoint_iUnion₂_left]
      exact fun j hj => hd j i hj
    obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
      (n := (⊤ : ℕ∞)) (modelWithCornersSelf ℝ ℝ) hcl (hK i) hdis
    exact ⟨χ, χ.contMDiff.contDiff, h0, h1⟩
  choose χ hχ hχ0 hχ1 using h1
  refine ⟨fun z => ∑ i, χ i z * g i z, ContDiff.sum fun i _ => (hχ i).mul (hg i), fun i => ?_⟩
  have h2 : ∀ᶠ z in 𝓝ˢ (K i), ∀ j, j ≠ i → χ j z = 0 := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => absurd hj h
    · have hsub : K i ⊆ ⋃ k ∈ {k | k ≠ j}, K k :=
        Set.subset_biUnion_of_mem (u := fun k => K k) (show i ∈ {k | k ≠ j} from fun h => hj h.symm)
      filter_upwards [(hχ0 j).filter_mono (nhdsSet_mono hsub)] with z hz _ using hz
  filter_upwards [h2, hχ1 i] with z hz hz1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, zero_mul]) (by simp), hz1, one_mul]

-- The real part of a complex polynomial on the real line.
private theorem exists_real_part (p : ℂ[X]) : ∃ q : ℝ[X], ∀ x : ℝ,
    q.eval x = (p.eval (x : ℂ)).re ∧ q.derivative.eval x = (p.derivative.eval (x : ℂ)).re ∧
      q.derivative.derivative.eval x = (p.derivative.derivative.eval (x : ℂ)).re := by
  have key : ∀ (n : ℕ) (a : ℂ) (x : ℝ),
      (monomial n a.re).eval x = ((monomial n a).eval (x : ℂ)).re := by
    intro n a x
    rw [eval_monomial, eval_monomial, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨r', hr'⟩ := hr
    refine ⟨p' + r', fun x => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hp' x
    obtain ⟨k1, k2, k3⟩ := hr' x
    simp only [derivative_add, eval_add, Complex.add_re, h1, h2, h3, k1, k2, k3, and_self]
  | monomial n a =>
    refine ⟨monomial n a.re, fun x => ⟨key n a x, ?_, ?_⟩⟩
    · rw [derivative_monomial, derivative_monomial, ← key]
      simp
    · rw [derivative_monomial, derivative_monomial, derivative_monomial, derivative_monomial, ← key]
      simp [mul_assoc]

-- Polynomial approximation of a smooth function with its first two derivatives.
private theorem exists_polynomial_two {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ z ∈ Set.Icc (-8 : ℝ) 8, |p.eval z - f z| ≤ ε ∧
      |p.derivative.eval z - deriv f z| ≤ ε ∧
      |p.derivative.derivative.eval z - deriv (deriv f) z| ≤ ε := by
  have hF : ContDiff ℝ ∞ (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  obtain ⟨p, hp, -⟩ := Polynomial.exists_polynomial_approx_derivatives_anchored 2
    (a := -8) (b := 8) (contDiff_infty.mp hF 2).contDiffOn hε
  obtain ⟨q, hq⟩ := exists_real_part p
  refine ⟨q, fun z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hq z
  have hu : UniqueDiffOn ℝ (Set.Icc (-8 : ℝ) 8) := uniqueDiffOn_Icc (by norm_num)
  have hit : ∀ j : ℕ, iteratedDerivWithin j (fun x => (f x : ℂ)) (Set.Icc (-8 : ℝ) 8) z =
      iteratedDeriv j (fun x => (f x : ℂ)) z := fun j =>
    iteratedDerivWithin_eq_iteratedDeriv hu (contDiff_infty.mp hF j).contDiffAt hz
  have hd1 : deriv (fun x => (f x : ℂ)) = fun x => ((deriv f x : ℝ) : ℂ) := by
    funext x
    exact ((hf.differentiable (by simp)) x).hasDerivAt.ofReal_comp.deriv
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hd2 : deriv (fun x => ((deriv f x : ℝ) : ℂ)) = fun x => ((deriv (deriv f) x : ℝ) : ℂ) := by
    funext x
    exact ((hf'.differentiable (by simp)) x).hasDerivAt.ofReal_comp.deriv
  have k0 := hp 0 (by norm_num) z hz
  have k1 := hp 1 (by norm_num) z hz
  have k2 := hp 2 le_rfl z hz
  rw [hit] at k0 k1 k2
  rw [iteratedDeriv_zero] at k0
  rw [iteratedDeriv_one, hd1] at k1
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2] at k2
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    refine le_trans ?_ k0
    have := Complex.abs_re_le_norm (p.eval (z : ℂ) - f z)
    simpa using this
  · rw [h2]
    refine le_trans ?_ k1
    have := Complex.abs_re_le_norm (p.derivative.eval (z : ℂ) - (deriv f z : ℝ))
    simpa using this
  · rw [h3]
    refine le_trans ?_ k2
    have := Complex.abs_re_le_norm (p.derivative.derivative.eval (z : ℂ) - (deriv (deriv f) z : ℝ))
    simpa using this

-- `E` is a function, with derivative `E'`, of size `η` with its first two derivatives.
private structure IsSmall (η : ℝ) (E E' : ℝ → ℝ) : Prop where
  hasDerivAt : ∀ z, HasDerivAt E (E' z) z
  bound : ∀ z, |E z| ≤ η
  bound_deriv : ∀ z, |E' z| ≤ η
  lipschitz : ∀ z w, |E' z - E' w| ≤ η * |z - w|

-- Cutting off a function which is small on an interval.
private theorem exists_cutoff : ∃ C > 0, ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → ∀ ε ≥ 0,
    (∀ z ∈ Set.Icc (-8 : ℝ) 8, |u z| ≤ ε ∧ |deriv u z| ≤ ε ∧ |deriv (deriv u) z| ≤ ε) →
    ∃ E E', IsSmall (C * ε) E E' ∧ ∀ z ∈ Set.Icc (-7 : ℝ) 7, E z = u z ∧ E' z = deriv u z := by
  let χ : ContDiffBump (0 : ℝ) := ⟨15 / 2, 8, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hχ' : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  have hχ'' : ContDiff ℝ ∞ (deriv (deriv χ)) := (contDiff_infty_iff_deriv.mp hχ').2
  obtain ⟨C₁, hC₁⟩ := χ.hasCompactSupport.deriv.exists_bound_of_continuous hχ'.continuous
  obtain ⟨C₂, hC₂⟩ := χ.hasCompactSupport.deriv.deriv.exists_bound_of_continuous hχ''.continuous
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  have d1 : ∀ z, HasDerivAt χ (deriv χ z) z := fun z =>
    (hχ.differentiable (by simp) z).hasDerivAt
  have d2 : ∀ z, HasDerivAt (deriv χ) (deriv (deriv χ) z) z := fun z =>
    (hχ'.differentiable (by simp) z).hasDerivAt
  have hout : ∀ z, z ∉ Set.Icc (-8 : ℝ) 8 → χ z = 0 ∧ deriv χ z = 0 ∧ deriv (deriv χ) z = 0 := by
    intro z hz
    have h1 : ∀ y, y ∈ (Set.Icc (-8 : ℝ) 8)ᶜ → χ y = 0 := by
      intro y hy
      refine χ.zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero]
      by_contra hcon
      push Not at hcon
      have := abs_le.mp hcon.le
      exact hy ⟨this.1, this.2⟩
    have h2 : (Set.Icc (-8 : ℝ) 8)ᶜ ∈ 𝓝 z := isClosed_Icc.isOpen_compl.mem_nhds hz
    have h3 : (χ : ℝ → ℝ) =ᶠ[𝓝 z] fun _ => 0 := by filter_upwards [h2] with y hy using h1 y hy
    have h4 := h3.deriv
    have h5 := h4.deriv
    refine ⟨h1 z hz, ?_, ?_⟩
    · have := h4.eq_of_nhds
      simpa using this
    · have := h5.eq_of_nhds
      simpa using this
  refine ⟨C₂ + 2 * C₁ + 1, by positivity, fun u hu ε hε hb => ?_⟩
  have hu' : ContDiff ℝ ∞ (deriv u) := (contDiff_infty_iff_deriv.mp hu).2
  have e1 : ∀ z, HasDerivAt u (deriv u z) z := fun z => (hu.differentiable (by simp) z).hasDerivAt
  have e2 : ∀ z, HasDerivAt (deriv u) (deriv (deriv u) z) z := fun z =>
    (hu'.differentiable (by simp) z).hasDerivAt
  have hχ1 : ∀ z, |χ z| ≤ 1 := fun z => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
  have g1 : ∀ z, HasDerivAt (fun z => χ z * u z) (deriv χ z * u z + χ z * deriv u z) z :=
    fun z => (d1 z).mul (e1 z)
  have g2 : ∀ z, HasDerivAt (fun z => deriv χ z * u z + χ z * deriv u z)
      ((deriv (deriv χ) z * u z + deriv χ z * deriv u z) +
        (deriv χ z * deriv u z + χ z * deriv (deriv u) z)) z :=
    fun z => ((d2 z).mul (e1 z)).add ((d1 z).mul (e2 z))
  have hprod : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := by
    intro a b A B ha hb
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have b0 : ∀ z, |χ z * u z| ≤ (C₂ + 2 * C₁ + 1) * ε := by
    intro z
    by_cases hz : z ∈ Set.Icc (-8 : ℝ) 8
    · have := hprod (hχ1 z) (hb z hz).1
      nlinarith
    · rw [(hout z hz).1, zero_mul, abs_zero]
      positivity
  have b1 : ∀ z, |deriv χ z * u z + χ z * deriv u z| ≤ (C₂ + 2 * C₁ + 1) * ε := by
    intro z
    by_cases hz : z ∈ Set.Icc (-8 : ℝ) 8
    · have h1 := hprod (hC₁ z) (hb z hz).1
      have h2 := hprod (hχ1 z) (hb z hz).2.1
      have h3 := abs_add_le (deriv χ z * u z) (χ z * deriv u z)
      nlinarith [mul_nonneg hC₁0 hε, mul_nonneg hC₂0 hε]
    · obtain ⟨h1, h2, -⟩ := hout z hz
      rw [h1, h2, zero_mul, zero_mul, add_zero, abs_zero]
      positivity
  have b2 : ∀ z, |(deriv (deriv χ) z * u z + deriv χ z * deriv u z) +
        (deriv χ z * deriv u z + χ z * deriv (deriv u) z)| ≤ (C₂ + 2 * C₁ + 1) * ε := by
    intro z
    by_cases hz : z ∈ Set.Icc (-8 : ℝ) 8
    · have h1 := hprod (hC₂ z) (hb z hz).1
      have h2 := hprod (hC₁ z) (hb z hz).2.1
      have h3 := hprod (hχ1 z) (hb z hz).2.2
      have h4 := abs_add_le (deriv (deriv χ) z * u z + deriv χ z * deriv u z)
        (deriv χ z * deriv u z + χ z * deriv (deriv u) z)
      have h5 := abs_add_le (deriv (deriv χ) z * u z) (deriv χ z * deriv u z)
      have h6 := abs_add_le (deriv χ z * deriv u z) (χ z * deriv (deriv u) z)
      nlinarith
    · obtain ⟨h1, h2, h3⟩ := hout z hz
      rw [h1, h2, h3]
      simp only [zero_mul, add_zero, abs_zero]
      positivity
  refine ⟨fun z => χ z * u z, fun z => deriv χ z * u z + χ z * deriv u z, ⟨g1, b0, b1, ?_⟩, ?_⟩
  · intro z w
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => deriv χ z * u z + χ z * deriv u z) (s := Set.univ)
      (fun x _ => (g2 x).hasDerivWithinAt) (fun x _ => b2 x) convex_univ (Set.mem_univ w)
      (Set.mem_univ z)
    exact this
  · intro z hz
    have hball : z ∈ Metric.ball (0 : ℝ) χ.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      change |z| < 15 / 2
      rw [abs_lt]
      constructor <;> linarith [hz.1, hz.2]
    have h1 := χ.eventuallyEq_one_of_mem_ball hball
    have h2 : χ z = 1 := h1.eq_of_nhds
    have h3 : deriv χ z = 0 := by
      have := h1.deriv.eq_of_nhds
      rw [this]
      exact deriv_const z 1
    simp only [h2, h3, one_mul, zero_mul, zero_add, and_self]

-- A smooth function agrees on an interval with a polynomial up to a small function.
private theorem exists_polynomial_small {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {η : ℝ} (hη : 0 < η) :
    ∃ (p : ℝ[X]) (E E' : ℝ → ℝ), IsSmall η E E' ∧ ∀ z ∈ Set.Icc (-7 : ℝ) 7,
      p.eval z = f z + E z ∧ p.derivative.eval z = deriv f z + E' z := by
  obtain ⟨C, hC, hcut⟩ := exists_cutoff
  obtain ⟨p, hp⟩ := exists_polynomial_two hf (div_pos hη hC)
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hpc : ContDiff ℝ ∞ (fun z => p.eval z) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℝ) p ∞
  have hu : ContDiff ℝ ∞ (fun z => p.eval z - f z) := hpc.sub hf
  have h1 : deriv (fun z => p.eval z - f z) = fun z => p.derivative.eval z - deriv f z := by
    funext z
    exact ((p.hasDerivAt z).sub (hf.differentiable (by simp) z).hasDerivAt).deriv
  have h2 : deriv (fun z => p.derivative.eval z - deriv f z) =
      fun z => p.derivative.derivative.eval z - deriv (deriv f) z := by
    funext z
    exact ((p.derivative.hasDerivAt z).sub (hf'.differentiable (by simp) z).hasDerivAt).deriv
  obtain ⟨E, E', hE, hE'⟩ := hcut _ hu (η / C) (div_pos hη hC).le (by
    intro z hz
    rw [h1, h2]
    exact hp z hz)
  rw [mul_div_cancel₀ _ hC.ne'] at hE
  refine ⟨p, E, E', hE, fun z hz => ?_⟩
  obtain ⟨k1, k2⟩ := hE' z hz
  rw [h1] at k2
  constructor <;> linarith

-- The position of a cell of a digit.
private theorem digit_center_le (j : Fin 100) : |digit j / multSq| ≤ 1 - 1 / 200 := by
  have h1 := abs_digit_le (j := j) (by omega)
  have h2 := multSq_bounds
  have h3 := multSq_pos
  have h4 := jac_sq
  rw [abs_div, abs_of_pos h3, div_le_iff₀ h3]
  rw [h4] at h1
  linarith

-- The radius of a cell of a digit.
private theorem digit_radius_le : (1 + gapWidth / 2 + 13 * jac ^ 2) / multSq ≤ 1 / 99 := by
  have h2 := multSq_bounds
  have h3 := multSq_pos
  have h4 := gapWidth_bounds
  rw [jac_sq, div_le_iff₀ h3]
  linarith

-- The upper end of the cells of the digits.
private theorem digit_cell_le (j : Fin 100) {z : ℝ}
    (hz : |z - digit j / multSq| ≤ (1 + gapWidth / 2 + 13 * jac ^ 2) / multSq) :
    z < 1 + gapWidth / 4 := by
  have h1 := (abs_le.mp (abs_digit_le (j := j) (by omega))).2
  have h2 := multSq_bounds
  have h3 := multSq_pos
  have h4 := gapWidth_bounds
  have h5 := (abs_le.mp hz).2
  have h6 : z ≤ (digit j + (1 + gapWidth / 2 + 13 * jac ^ 2)) / multSq := by
    rw [add_div]; linarith
  refine h6.trans_lt ?_
  rw [div_lt_iff₀ h3]
  rw [jac_sq] at *
  have h7 : 100 * (gapWidth / 4) ≤ multSq * (gapWidth / 4) := by gcongr <;> linarith
  linarith

private theorem disjoint_digits {j k : Fin 100} (hjk : j < k) {z : ℝ}
    (h1 : |z - digit j / multSq| ≤ (1 + gapWidth / 2 + 13 * jac ^ 2) / multSq)
    (h2 : |z - digit k / multSq| ≤ (1 + gapWidth / 2 + 13 * jac ^ 2) / multSq) : False := by
  have h3 := multSq_pos
  have h4 := gapWidth_bounds
  have h5 := (abs_le.mp h1).2
  have h6 := (abs_le.mp h2).1
  have h7 : (digit k - digit j) / multSq ≤ (2 * (1 + gapWidth / 2 + 13 * jac ^ 2)) / multSq := by
    rw [sub_div, mul_div_assoc]
    linarith
  rw [div_le_div_iff_of_pos_right h3] at h7
  have h8 : digit k - digit j = 2 * ((k : ℝ) - j) * (1 + gapWidth) := by
    rw [digit, digit, gapWidth]; ring
  have h9 : (1 : ℝ) ≤ (k : ℝ) - j := by
    have : (j : ℕ) + 1 ≤ k := hjk
    have h10 : ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  rw [h8, jac_sq] at h7
  nlinarith

-- The cells are pairwise disjoint.
private theorem disjoint_cells {κ κ' : Cell} (h : κ ≠ κ') :
    Disjoint (Metric.closedBall κ.center κ.radius) (Metric.closedBall κ'.center κ'.radius) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  rw [Metric.mem_closedBall, Real.dist_eq] at hz hz'
  have hg := gapWidth_bounds
  have ha : ∀ j : Fin 100, |z - (Cell.a j).center| ≤ (Cell.a j).radius → z < 1 + gapWidth / 4 :=
    fun j hj => digit_cell_le j hj
  have hx : |z - Cell.x.center| ≤ Cell.x.radius → 1 + gapWidth / 4 ≤ z ∧ z ≤ 2 := by
    intro h
    have h1 := abs_le.mp h
    change -(gapWidth / 4) ≤ z - (1 + gapWidth / 2) ∧ z - (1 + gapWidth / 2) ≤ gapWidth / 4 at h1
    constructor <;> linarith
  have ho : |z - Cell.o.center| ≤ Cell.o.radius → 28 / 10 ≤ z ∧ z ≤ 32 / 10 := by
    intro h
    have h1 := abs_le.mp h
    change -(1 / 5 : ℝ) ≤ z - 3 ∧ z - 3 ≤ 1 / 5 at h1
    constructor <;> linarith
  have hb0 : |z - (Cell.b false).center| ≤ (Cell.b false).radius → 42 / 10 ≤ z ∧ z ≤ 44 / 10 := by
    intro h
    have h1 := abs_le.mp h
    change -(1 / 10 : ℝ) ≤ z - 43 / 10 ∧ z - 43 / 10 ≤ 1 / 10 at h1
    constructor <;> linarith
  have hb1 : |z - (Cell.b true).center| ≤ (Cell.b true).radius → 48 / 10 ≤ z ∧ z ≤ 5 := by
    intro h
    have h1 := abs_le.mp h
    change -(1 / 10 : ℝ) ≤ z - 49 / 10 ∧ z - 49 / 10 ≤ 1 / 10 at h1
    constructor <;> linarith
  have hc : ∀ i : Fin 16, |z - (Cell.c i).center| ≤ (Cell.c i).radius →
      |z - (54 / 10 + (i : ℝ) / 50)| ≤ 1 / 1000 ∧ 53 / 10 ≤ z := by
    intro i h
    have h2 : (Cell.c i).center = 54 / 10 + ((i : ℕ) : ℝ) / 50 := by
      change 54 / 10 + (((i : ℕ) % 16 : ℕ) : ℝ) / 50 = _
      rw [Nat.mod_eq_of_lt i.isLt]
    have h3 : (Cell.c i).radius = 1 / 1000 := rfl
    rw [h2, h3] at h
    have h4 := abs_le.mp h
    have h5 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨h, by linarith⟩
  have hcc : ∀ i j : Fin 16, i < j → |z - (54 / 10 + (i : ℝ) / 50)| ≤ 1 / 1000 →
      |z - (54 / 10 + (j : ℝ) / 50)| ≤ 1 / 1000 → False := by
    intro i j hij h1 h2
    have h3 := abs_le.mp h1
    have h4 := abs_le.mp h2
    have h5 : (i : ℕ) + 1 ≤ j := hij
    have h6 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h5
    linarith
  rcases κ with j | _ | _ | e | i <;> rcases κ' with j' | _ | _ | e' | i'
  · rcases lt_trichotomy j j' with h1 | rfl | h1
    · exact disjoint_digits h1 hz hz'
    · exact h rfl
    · exact disjoint_digits h1 hz' hz
  · linarith [ha j hz, (ho hz').1]
  · linarith [ha j hz, (hx hz').1]
  · cases e'
    · linarith [ha j hz, (hb0 hz').1]
    · linarith [ha j hz, (hb1 hz').1]
  · linarith [ha j hz, (hc i' hz').2]
  · linarith [ha j' hz', (ho hz).1]
  · exact h rfl
  · linarith [ho hz, (hx hz').2, (ho hz).1]
  · cases e'
    · linarith [(ho hz).2, (hb0 hz').1]
    · linarith [(ho hz).2, (hb1 hz').1]
  · linarith [(ho hz).2, (hc i' hz').2]
  · linarith [ha j' hz', (hx hz).1]
  · linarith [(hx hz).2, (ho hz').1]
  · exact h rfl
  · cases e'
    · linarith [(hx hz).2, (hb0 hz').1]
    · linarith [(hx hz).2, (hb1 hz').1]
  · linarith [(hx hz).2, (hc i' hz').2]
  · cases e
    · linarith [ha j' hz', (hb0 hz).1]
    · linarith [ha j' hz', (hb1 hz).1]
  · cases e
    · linarith [(ho hz').2, (hb0 hz).1]
    · linarith [(ho hz').2, (hb1 hz).1]
  · cases e
    · linarith [(hx hz').2, (hb0 hz).1]
    · linarith [(hx hz').2, (hb1 hz).1]
  · cases e <;> cases e'
    · exact h rfl
    · linarith [(hb0 hz).2, (hb1 hz').1]
    · linarith [(hb0 hz').2, (hb1 hz).1]
    · exact h rfl
  · cases e
    · linarith [(hb0 hz).2, (hc i' hz').2]
    · linarith [(hb1 hz).2, (hc i' hz').2]
  · linarith [ha j' hz', (hc i hz).2]
  · linarith [(ho hz').2, (hc i hz).2]
  · linarith [(hx hz').2, (hc i hz).2]
  · cases e'
    · linarith [(hb0 hz').2, (hc i hz).2]
    · linarith [(hb1 hz').2, (hc i hz).2]
  · rcases lt_trichotomy i i' with h1 | rfl | h1
    · exact hcc i i' h1 (hc i hz).1 (hc i' hz').1
    · exact h rfl
    · exact hcc i' i h1 (hc i' hz').1 (hc i hz).1

-- The second order Taylor estimate for a polynomial near a bounded set.
private theorem exists_taylor_bound (p : ℂ[X]) : ∃ K ≥ 0, ∀ a : ℂ, ‖a‖ ≤ 10 → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
    ‖p.eval (a + ζ) - p.eval a - p.derivative.eval a * ζ‖ ≤ K * ‖ζ‖ ^ 2 := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 11).exists_bound_of_continuousOn
    p.derivative.derivative.continuous.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp))
  refine ⟨K, hK0, fun a ha ζ hζ => ?_⟩
  have hball : ∀ ξ ∈ Metric.closedBall (0 : ℂ) ‖ζ‖, a + ξ ∈ Metric.closedBall (0 : ℂ) 11 := by
    intro ξ hξ
    rw [mem_closedBall_zero_iff] at hξ ⊢
    exact (norm_add_le _ _).trans (by linarith)
  have h1 : ∀ ξ ∈ Metric.closedBall (0 : ℂ) ‖ζ‖,
      ‖p.derivative.eval (a + ξ) - p.derivative.eval a‖ ≤ K * ‖ζ‖ := by
    intro ξ hξ
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := K)
      (f := fun ξ => p.derivative.eval (a + ξ)) (s := Metric.closedBall (0 : ℂ) ‖ζ‖)
      (f' := fun ξ => p.derivative.derivative.eval (a + ξ))
      (fun x _ => ((p.derivative.hasDerivAt (a + x)).comp_const_add a x).hasDerivWithinAt)
      (fun x hx => hK _ (hball x hx)) (convex_closedBall _ _)
      (Metric.mem_closedBall_self (norm_nonneg _)) hξ
    rw [add_zero, sub_zero] at this
    refine this.trans ?_
    rw [mem_closedBall_zero_iff] at hξ
    gcongr
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := K * ‖ζ‖)
      (f := fun ξ => p.eval (a + ξ) - p.derivative.eval a * ξ)
      (s := Metric.closedBall (0 : ℂ) ‖ζ‖)
      (f' := fun ξ => p.derivative.eval (a + ξ) - p.derivative.eval a)
      (fun x _ => (((p.hasDerivAt (a + x)).comp_const_add a x).sub
        (by simpa using (hasDerivAt_id x).const_mul (p.derivative.eval a))).hasDerivWithinAt)
      h1 (convex_closedBall _ _)
      (Metric.mem_closedBall_self (norm_nonneg _)) (y := ζ) (by simp)
  rw [add_zero, mul_zero, sub_zero, sub_zero] at h2
  calc _ = ‖p.eval (a + ζ) - p.derivative.eval a * ζ - p.eval a‖ := by congr 1; ring
    _ ≤ K * ‖ζ‖ * ‖ζ‖ := h2
    _ = _ := by ring

-- The germ prescribed on a cell.
private noncomputable def branch : Cell → ℝ → ℝ
  | .c i => fun z => 3 + 10 * (z - critPoint i) ^ 2
  | κ => fun z => mult * z - κ.offset

private theorem branch_reg {κ : Cell} (h : ∀ i, κ ≠ .c i) :
    branch κ = fun z => mult * z - κ.offset := by
  cases κ with
  | c i => exact absurd rfl (h i)
  | _ => rfl

private theorem contDiff_branch (κ : Cell) : ContDiff ℝ ∞ (branch κ) := by
  by_cases h : ∀ i, κ ≠ .c i
  · rw [branch_reg h]
    fun_prop
  · push Not at h
    obtain ⟨i, rfl⟩ := h
    change ContDiff ℝ ∞ fun z => 3 + 10 * (z - critPoint i) ^ 2
    fun_prop

private theorem cell_subset (κ : Cell) {z : ℝ} (hz : |z - κ.center| ≤ κ.radius) :
    z ∈ Set.Icc (-7 : ℝ) 7 := by
  have hg := gapWidth_bounds
  have h1 := abs_le.mp hz
  rcases κ with j | _ | _ | e | i
  · have h2 := abs_le.mp (digit_center_le j)
    have h3 := digit_radius_le
    change -((1 + gapWidth / 2 + 13 * jac ^ 2) / multSq) ≤ z - digit j / multSq ∧
      z - digit j / multSq ≤ (1 + gapWidth / 2 + 13 * jac ^ 2) / multSq at h1
    constructor <;> linarith
  · change -(1 / 5 : ℝ) ≤ z - 3 ∧ z - 3 ≤ 1 / 5 at h1
    constructor <;> linarith
  · change -(gapWidth / 4) ≤ z - (1 + gapWidth / 2) ∧ z - (1 + gapWidth / 2) ≤ gapWidth / 4 at h1
    constructor <;> linarith
  · cases e
    · change -(1 / 10 : ℝ) ≤ z - 43 / 10 ∧ z - 43 / 10 ≤ 1 / 10 at h1
      constructor <;> linarith
    · change -(1 / 10 : ℝ) ≤ z - 49 / 10 ∧ z - 49 / 10 ≤ 1 / 10 at h1
      constructor <;> linarith
  · change -(1 / 1000 : ℝ) ≤ z - critPoint i ∧ z - critPoint i ≤ 1 / 1000 at h1
    have h2 := critPoint_mem i
    constructor <;> linarith [h2.1, h2.2]

/-- `P` is a family of real polynomials with sixteen parameters which, up to the functions `E t` and
their derivatives `E' t`, is affine on the cells of the branches and quadratic near the critical
points, with critical values `3 + t i`. -/
structure IsFamily (P : (Fin 16 → ℝ) → ℝ[X]) (E E' : (Fin 16 → ℝ) → ℝ → ℝ) : Prop where
  /-- If all parameters are at most `1` in absolute value, `E t` is a perturbation with derivative
  `E' t`. -/
  pert : ∀ t, (∀ i, |t i| ≤ 1) → IsPerturbation (E t) (E' t)
  /-- `E` is Lipschitz in the parameters with constant `tiny`, uniformly in the position. -/
  lipschitz : ∀ t t' z, |E t z - E t' z| ≤ tiny * ‖t - t'‖
  /-- `E'` is Lipschitz in the parameters with constant `tiny`, uniformly in the position. -/
  lipschitz_deriv : ∀ t t' z, |E' t z - E' t' z| ≤ tiny * ‖t - t'‖
  /-- On a cell which is not that of a critical point the polynomial `P t` and its derivative are
  those of the affine branch of the cell, up to `E t` and `E' t`. -/
  reg : ∀ t (κ : Cell) z, (∀ i, κ ≠ .c i) → |z - κ.center| ≤ κ.radius →
    (P t).eval z = mult * z - κ.offset + E t z ∧ (P t).derivative.eval z = mult + E' t z
  /-- Near the critical point with index `i` the polynomial `P t` and its derivative are those of
  the quadratic function `3 + t i + 10 * (z - critPoint i) ^ 2`, up to `E t` and `E' t`. -/
  crit : ∀ t (i : Fin 16) z, |z - critPoint i| ≤ 1 / 1000 →
    (P t).eval z = 3 + t i + 10 * (z - critPoint i) ^ 2 + E t z ∧
      (P t).derivative.eval z = 20 * (z - critPoint i) + E' t z
  /-- The remainder of the first order Taylor formula on the complex plane at the real points of
  absolute value at most `10` is quadratic, uniformly in the parameters of absolute value at most
  `1`. -/
  taylor : ∃ K ≥ 1, ∀ t, (∀ i, |t i| ≤ 1) → ∀ a : ℝ, |a| ≤ 10 → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
    ‖((P t).map Complex.ofRealHom).eval (a + ζ) - ((P t).map Complex.ofRealHom).eval (a : ℂ) -
      ((P t).map Complex.ofRealHom).derivative.eval (a : ℂ) * ζ‖ ≤ K * ‖ζ‖ ^ 2

/-- There is a family of real polynomials satisfying `IsFamily`. -/
theorem exists_isFamily : ∃ P E E', IsFamily P E E' := by
  classical
  have hcl : ∀ κ : Cell, IsClosed (Metric.closedBall κ.center κ.radius) := fun _ =>
    Metric.isClosed_closedBall
  have hη : 0 < tiny / 17 := div_pos tiny_pos (by norm_num)
  -- the main function and the functions moving the critical values
  obtain ⟨f, hf, hfκ⟩ := exists_smooth_selection hcl (fun _ _ h => disjoint_cells h)
    contDiff_branch
  have hsel := fun i : Fin 16 => exists_smooth_selection hcl (fun _ _ h => disjoint_cells h)
    (g := fun κ _ => if κ = .c i then (1 : ℝ) else 0) (fun _ => contDiff_const)
  choose h hh hhκ using hsel
  obtain ⟨p, E₀, E₀', hE₀, hp⟩ := exists_polynomial_small hf hη
  choose q H H' hH hq using fun i => exists_polynomial_small (hh i) hη
  -- values and derivatives on the cells
  have hval : ∀ (κ : Cell) (z : ℝ), |z - κ.center| ≤ κ.radius →
      f z = branch κ z ∧ deriv f z = deriv (branch κ) z := by
    intro κ z hz
    have h1 := (eventually_nhdsSet_iff_forall.mp (hfκ κ)) z (by rwa [Metric.mem_closedBall])
    exact ⟨h1.self_of_nhds, EventuallyEq.deriv_eq h1⟩
  have hvalh : ∀ (i : Fin 16) (κ : Cell) (z : ℝ), |z - κ.center| ≤ κ.radius →
      h i z = (if κ = .c i then (1 : ℝ) else 0) ∧ deriv (h i) z = 0 := by
    intro i κ z hz
    have h1 := (eventually_nhdsSet_iff_forall.mp (hhκ i κ)) z (by rwa [Metric.mem_closedBall])
    refine ⟨h1.self_of_nhds, ?_⟩
    rw [EventuallyEq.deriv_eq h1]
    exact deriv_const z _
  refine ⟨fun t => p + ∑ i, C (t i) * q i, fun t z => E₀ z + ∑ i, t i * H i z,
    fun t z => E₀' z + ∑ i, t i * H' i z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the perturbations are small
    intro t ht
    have hsum : ∀ a : Fin 16 → ℝ, ∀ B ≥ 0, (∀ i, |a i| ≤ B) → |∑ i, t i * a i| ≤ 16 * B := by
      intro a B hB ha
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |t i * a i| ≤ ∑ _i : Fin 16, B := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            calc |t i| * |a i| ≤ 1 * B := mul_le_mul (ht i) (ha i) (abs_nonneg _) zero_le_one
              _ = B := one_mul B
        _ = 16 * B := by simp
    refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun z w => ?_⟩
    · exact (hE₀.hasDerivAt z).fun_add
        (HasDerivAt.fun_sum fun i _ => ((hH i).hasDerivAt z).const_mul (t i))
    · have h1 := hsum (fun i => H i z) _ hη.le fun i => (hH i).bound z
      have h2 := hE₀.bound z
      have h3 := abs_add_le (E₀ z) (∑ i, t i * H i z)
      linarith
    · have h1 := hsum (fun i => H' i z) _ hη.le fun i => (hH i).bound_deriv z
      have h2 := hE₀.bound_deriv z
      have h3 := abs_add_le (E₀' z) (∑ i, t i * H' i z)
      linarith
    · have h1 := hsum (fun i => H' i z - H' i w) (tiny / 17 * |z - w|) (by positivity)
        fun i => (hH i).lipschitz z w
      have h2 := hE₀.lipschitz z w
      have h3 := abs_add_le (E₀' z - E₀' w) (∑ i, t i * (H' i z - H' i w))
      have e1 : E₀' z + ∑ i, t i * H' i z - (E₀' w + ∑ i, t i * H' i w) =
          (E₀' z - E₀' w) + ∑ i, t i * (H' i z - H' i w) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [e1]
      linarith
  · intro t t' z
    have e1 : E₀ z + ∑ i, t i * H i z - (E₀ z + ∑ i, t' i * H i z) =
        ∑ i, (t i - t' i) * H i z := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |(t i - t' i) * H i z| ≤ ∑ _i : Fin 16, ‖t - t'‖ * (tiny / 17) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (norm_le_pi_norm (t - t') i) ((hH i).bound z) (abs_nonneg _)
            (norm_nonneg _)
      _ = 16 * (‖t - t'‖ * (tiny / 17)) := by simp
      _ ≤ _ := by nlinarith [norm_nonneg (t - t'), tiny_pos]
  · intro t t' z
    have e1 : E₀' z + ∑ i, t i * H' i z - (E₀' z + ∑ i, t' i * H' i z) =
        ∑ i, (t i - t' i) * H' i z := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |(t i - t' i) * H' i z| ≤ ∑ _i : Fin 16, ‖t - t'‖ * (tiny / 17) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (norm_le_pi_norm (t - t') i) ((hH i).bound_deriv z) (abs_nonneg _)
            (norm_nonneg _)
      _ = 16 * (‖t - t'‖ * (tiny / 17)) := by simp
      _ ≤ _ := by nlinarith [norm_nonneg (t - t'), tiny_pos]
  · intro t κ z hκ hz
    have hz7 := cell_subset κ hz
    obtain ⟨k1, k2⟩ := hp z hz7
    obtain ⟨k3, k4⟩ := hval κ z hz
    have k5 : ∀ i, (q i).eval z = H i z ∧ (q i).derivative.eval z = H' i z := by
      intro i
      obtain ⟨m1, m2⟩ := hq i z hz7
      obtain ⟨m3, m4⟩ := hvalh i κ z hz
      rw [m3, ite_eq_right (hκ i), zero_add] at m1
      rw [m4, zero_add] at m2
      exact ⟨m1, m2⟩
    have k6 : deriv (branch κ) z = mult := by
      rw [branch_reg hκ]
      simp
    constructor
    · rw [eval_add, eval_finsetSum, k1, k3, branch_reg hκ]
      simp only [eval_mul, eval_C, (k5 _).1]
      ring
    · rw [derivative_add, eval_add, derivative_sum, eval_finsetSum, k2, k4, k6]
      simp only [derivative_C_mul, eval_mul, eval_C, (k5 _).2]
      ring
  · intro t i z hz
    have hz' : |z - (Cell.c i).center| ≤ (Cell.c i).radius := hz
    have hz7 := cell_subset _ hz'
    obtain ⟨k1, k2⟩ := hp z hz7
    obtain ⟨k3, k4⟩ := hval _ z hz'
    have k5 : ∀ j, (q j).eval z = (if i = j then 1 else 0) + H j z ∧
        (q j).derivative.eval z = H' j z := by
      intro j
      obtain ⟨m1, m2⟩ := hq j z hz7
      obtain ⟨m3, m4⟩ := hvalh j _ z hz'
      rw [m3] at m1
      rw [m4, zero_add] at m2
      refine ⟨?_, m2⟩
      rw [m1]
      simp only [Cell.c.injEq]
    have k6 : deriv (branch (.c i)) z = 20 * (z - critPoint i) := by
      have h1 : HasDerivAt (fun z : ℝ => 3 + 10 * (z - critPoint i) ^ 2)
          (20 * (z - critPoint i)) z := by
        have h2 := (((hasDerivAt_id z).sub_const (critPoint i)).pow 2).const_mul (10 : ℝ)
        have h3 := h2.const_add 3
        refine h3.congr_deriv ?_
        simp only [id_eq]
        push_cast
        ring
      exact h1.deriv
    have k7 : branch (.c i) z = 3 + 10 * (z - critPoint i) ^ 2 := rfl
    constructor
    · rw [eval_add, eval_finsetSum, k1, k3, k7]
      simp only [eval_mul, eval_C, (k5 _).1, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    · rw [derivative_add, eval_add, derivative_sum, eval_finsetSum, k2, k4, k6]
      simp only [derivative_C_mul, eval_mul, eval_C, (k5 _).2]
      ring
  · obtain ⟨K₀, hK₀, hK₀'⟩ := exists_taylor_bound (p.map Complex.ofRealHom)
    choose K hK hK' using fun i => exists_taylor_bound ((q i).map Complex.ofRealHom)
    refine ⟨1 + K₀ + ∑ i, K i, ?_, fun t ht a ha ζ hζ => ?_⟩
    · have : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => hK i
      linarith
    · have ha' : ‖(a : ℂ)‖ ≤ 10 := by rwa [Complex.norm_real]
      have e1 : ((p + ∑ i, C (t i) * q i).map Complex.ofRealHom) =
          p.map Complex.ofRealHom + ∑ i, C ((t i : ℝ) : ℂ) * (q i).map Complex.ofRealHom := by
        rw [Polynomial.map_add, Polynomial.map_sum]
        simp only [Polynomial.map_mul, Polynomial.map_C, Complex.ofRealHom_eq_coe]
      rw [e1, derivative_add, derivative_sum, eval_add, eval_add, eval_add, eval_finsetSum,
        eval_finsetSum, eval_finsetSum]
      simp only [derivative_C_mul, eval_mul, eval_C]
      have e2 : ∀ A B : ℂ, ∀ u v w : Fin 16 → ℂ, ∀ A' B' C' : ℂ,
          A' + ∑ i, (t i : ℂ) * u i - (B' + ∑ i, (t i : ℂ) * v i) -
            (C' + ∑ i, (t i : ℂ) * w i) * ζ =
          (A' - B' - C' * ζ) + ∑ i, (t i : ℂ) * (u i - v i - w i * ζ) := by
        intro A B u v w A' B' C'
        simp only [mul_sub, Finset.sum_sub_distrib, add_mul, Finset.sum_mul, mul_assoc]
        ring
      rw [e2 0 0]
      refine (norm_add_le _ _).trans ?_
      have h1 := hK₀' a ha' ζ hζ
      have h2 : ‖∑ i, (t i : ℂ) * (((q i).map Complex.ofRealHom).eval (a + ζ) -
          ((q i).map Complex.ofRealHom).eval (a : ℂ) -
          ((q i).map Complex.ofRealHom).derivative.eval (a : ℂ) * ζ)‖ ≤ (∑ i, K i) * ‖ζ‖ ^ 2 := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_real]
        calc _ ≤ 1 * (K i * ‖ζ‖ ^ 2) :=
              mul_le_mul (ht i) (hK' i a ha' ζ hζ) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      have h3 : 0 ≤ ‖ζ‖ ^ 2 := by positivity
      nlinarith

end MathlibExt.Dynamics.HenonWanderingDomain
