/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.ODE.ExistUnique
public import MathlibExt.Analysis.ODE.MaximalSolution
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup

set_option autoImplicit false

public section

/-!
# Global solution of the finite-type branching Riccati equation

Proves global existence, uniqueness, and semigroup comparison bounds on `[0, ∞)` for the
finite-state branching Riccati initial value problem `u' = A *ᵥ u - (γ / 2) • u ^ 2`, `u 0 = f`.

## References

* [K. Fleischmann and J. M. Swart, *Trimmed trees and embedded particle systems* (§1.2, equation
  (1.7), p. 5; §2.3.1, equation (2.43) and Lemmas 25–26, pp. 25–26 of the arXiv
  reprint)][fleischmann2004trimmed]
-/

open Matrix ProbabilityTheory

namespace WantedExt.Probability.FiniteTypeBranchingRiccatiWanted

section Helpers

/-- Clamping a real number to `[0, M]`. -/
private def clamp0 (M x : ℝ) : ℝ := max 0 (min M x)

private lemma clamp0_nonneg (M x : ℝ) : 0 ≤ clamp0 M x := le_max_left _ _

private lemma clamp0_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : clamp0 M x ≤ M :=
  max_le hM (min_le_left _ _)

private lemma clamp0_eq_self {M x : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) : clamp0 M x = x := by
  simp [clamp0, min_eq_right hxM, max_eq_right hx0]

private lemma lipschitzWith_clamp0 (M : ℝ) : LipschitzWith 1 (clamp0 M) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 : |max 0 (min M x) - max 0 (min M y)| ≤ |min M x - min M y| := by
    rw [max_def, max_def]
    split_ifs <;> rw [abs_sub_le_iff] <;>
      constructor <;> linarith [le_abs_self (min M x - min M y), neg_le_abs (min M x - min M y)]
  have h2 : |min M x - min M y| ≤ |x - y| := by
    rw [min_def, min_def]
    split_ifs <;> rw [abs_sub_le_iff] <;>
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  exact h1.trans h2

private lemma lipschitzWith_sqClamp0 {M : ℝ} (hM : 0 ≤ M) :
    LipschitzWith ⟨2 * M, by positivity⟩ (fun x : ℝ => (clamp0 M x) ^ 2) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, sq_sub_sq, abs_mul]
  have hsum : |clamp0 M x + clamp0 M y| ≤ 2 * M := by
    rw [abs_of_nonneg (add_nonneg (clamp0_nonneg M x) (clamp0_nonneg M y))]
    linarith [clamp0_le hM x, clamp0_le hM y]
  have hdiff : |clamp0 M x - clamp0 M y| ≤ |x - y| := by
    simpa [Real.dist_eq] using (lipschitzWith_clamp0 M).dist_le_mul x y
  exact (mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)).trans_eq rfl

private lemma norm_sqClamp_sub_le {E : Type*} [Fintype E] {M : ℝ} (hM : 0 ≤ M)
    (x y : E → ℝ) :
    ‖(fun i => (clamp0 M (x i)) ^ 2) - (fun i => (clamp0 M (y i)) ^ 2)‖ ≤
      (2 * M) * dist x y := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hM) dist_nonneg)]
  intro i
  have h1 := (lipschitzWith_sqClamp0 hM).dist_le_mul (x i) (y i)
  rw [Real.dist_eq, Real.dist_eq] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) i)
    (mul_nonneg zero_le_two hM))

private lemma ctmcTransition_mulVec_deriv {E : Type*} [Fintype E] [DecidableEq E]
    (A : Matrix E E ℝ) (f : E → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ctmcTransition A s *ᵥ f) (A *ᵥ (ctmcTransition A t *ᵥ f)) t := by
  let _ : NormedRing (Matrix E E ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix E E ℝ) := Matrix.linftyOpNormedAlgebra
  let L : Matrix E E ℝ →L[ℝ] (E → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun M => M *ᵥ f
      map_add' := fun M N => Matrix.add_mulVec M N f
      map_smul' := fun c M => Matrix.smul_mulVec c M f }
  have h1 := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ctmcTransition_backward A t)
  exact (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ctmcTransition_backward A t)).congr_deriv
    (Matrix.mulVec_mulVec f A (ctmcTransition A t)).symm

private lemma ctmcTransition_mulVec_le_norm {E : Type*} [Fintype E] [DecidableEq E]
    (A : Matrix E E ℝ) (hA : IsRateMatrix A) (f : E → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : E) :
    (ctmcTransition A t *ᵥ f) i ≤ ‖f‖ := by
  calc (ctmcTransition A t *ᵥ f) i = ∑ j, ctmcTransition A t i j * f j := rfl
    _ ≤ ∑ j, ctmcTransition A t i j * ‖f‖ := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_
          (hA.ctmcTransition_nonneg ht i j)
        exact (le_abs_self _).trans (norm_le_pi_norm f j)
    _ = (∑ j, ctmcTransition A t i j) * ‖f‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖f‖ := by rw [hA.sum_ctmcTransition t i, one_mul]

/-- **Coordinatewise minimum principle for rate-matrix ODEs.** If `d : ℝ → E → ℝ` is continuous
on `[0, T]`, nonnegative at `0`, and satisfies `d' t i ≥ (A *ᵥ d t) i` on `(0, T]`, then
`0 ≤ d t i` on `[0, T]`. -/
private lemma nonneg_of_rate_ode {E : Type*} [Fintype E] [Nonempty E]
    (A : Matrix E E ℝ) (hA : IsRateMatrix A) {T : ℝ} (hT : 0 ≤ T)
    (d d' : ℝ → E → ℝ) (hdcont : ContinuousOn d (Set.Icc 0 T))
    (hd0 : ∀ i, 0 ≤ d 0 i)
    (hderiv : ∀ t ∈ Set.Ioc 0 T, HasDerivAt d (d' t) t)
    (hineq : ∀ t ∈ Set.Ioc 0 T, ∀ i, d t i < 0 → (A *ᵥ d t) i ≤ d' t i) :
    ∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ d t i := by
  classical
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  by_contra hneg
  push Not at hneg
  obtain ⟨t₁, ht₁, i₁, hlt₁⟩ := hneg
  let w : ℝ → E → ℝ := fun s i => Real.exp (-s) * d s i
  have hwcont : ∀ i, ContinuousOn (fun s => w s i) (Set.Icc 0 T) := fun i =>
    (Real.continuous_exp.comp continuous_neg).continuousOn.mul ((continuousOn_pi.1 hdcont) i)
  have hmin_each : ∀ i : E, ∃ t_i ∈ Set.Icc 0 T, IsMinOn (fun s => w s i) (Set.Icc 0 T) t_i :=
    fun i => isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT⟩ (hwcont i)
  choose t_min ht_min_mem ht_min using hmin_each
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_min_image (fun i => w (t_min i) i)
    Finset.univ_nonempty
  set t₀ : ℝ := t_min i₀
  have ht₀ : t₀ ∈ Set.Icc 0 T := ht_min_mem i₀
  have hmin : ∀ t ∈ Set.Icc 0 T, ∀ j : E, w t₀ i₀ ≤ w t j := fun t ht j =>
    (hi₀ j (Finset.mem_univ j)).trans (ht_min j ht)
  have hw0 : w t₀ i₀ < 0 := by
    have hle := hmin t₁ ht₁ i₁
    have h1 : w t₁ i₁ < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hlt₁
    linarith
  have ht₀pos : 0 < t₀ := by
    rcases ht₀.1.eq_or_lt with h | h
    · have : 0 ≤ w 0 i₀ := mul_nonneg (Real.exp_pos _).le (hd0 i₀)
      rw [← h] at hw0
      linarith
    · exact h
  have hd_neg : d t₀ i₀ < 0 := by
    by_contra hge
    rw [not_lt] at hge
    have : 0 ≤ w t₀ i₀ := mul_nonneg (Real.exp_pos _).le hge
    linarith
  have hcoord : ∀ j, d t₀ i₀ ≤ d t₀ j := by
    intro j
    have hle : w t₀ i₀ ≤ w t₀ j := hmin t₀ ht₀ j
    simp only [w] at hle
    exact (mul_le_mul_iff_right₀ (Real.exp_pos (-t₀))).1 hle
  have hAd : 0 ≤ (A *ᵥ d t₀) i₀ := by
    have hrow : (A *ᵥ (fun _ => d t₀ i₀)) i₀ = 0 := by
      have := congrFun (hA.mulVec_one) i₀
      calc (A *ᵥ (fun _ => d t₀ i₀)) i₀ = ∑ j, A i₀ j * d t₀ i₀ := rfl
        _ = (∑ j, A i₀ j) * d t₀ i₀ := (Finset.sum_mul _ _ _).symm
        _ = 0 := by
            have hsum : ∑ j, A i₀ j = 0 := by simpa [Matrix.mulVec, dotProduct] using this
            rw [hsum, zero_mul]
    rw [← hrow]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases eq_or_ne j i₀ with rfl | hne_j
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (hcoord j) (hA.nonneg_of_ne hne_j.symm)
  have hdw : HasDerivAt (fun s => w s i₀)
      (Real.exp (-t₀) * (d' t₀ i₀ - d t₀ i₀)) t₀ := by
    have hde : HasDerivAt (fun s => d s i₀) (d' t₀ i₀) t₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ) i₀).hasFDerivAt.comp_hasDerivAt
        t₀ (hderiv t₀ ⟨ht₀pos, ht₀.2⟩)
    have hexp : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t₀)) t₀ := by
      simpa using (hasDerivAt_neg t₀).exp
    convert hexp.mul hde using 1
    ring
  have hslope : ∀ s ∈ Set.Iio t₀ ∩ Set.Ici 0,
      slope (fun s => w s i₀) t₀ s ≤ 0 := by
    intro s ⟨hs1, hs2⟩
    have hle : w t₀ i₀ ≤ w s i₀ := hmin s ⟨hs2, hs1.le.trans ht₀.2⟩ i₀
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hle) (sub_nonpos.2 hs1.le)
  have hle0 : Real.exp (-t₀) * (d' t₀ i₀ - d t₀ i₀) ≤ 0 := by
    have hten := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t₀)).1
      (hdw.hasDerivWithinAt (s := Set.Iio t₀))
    have hmem : Set.Iio t₀ ∩ Set.Ici 0 ∈ nhdsWithin t₀ (Set.Iio t₀) :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ici_mem_nhds ht₀pos))
    have hev : ∀ᶠ s in nhdsWithin t₀ (Set.Iio t₀),
        slope (fun s => w s i₀) t₀ s ≤ 0 := by
      filter_upwards [hmem] with s hs
      exact hslope s hs
    exact le_of_tendsto hten hev
  have hpos : 0 < Real.exp (-t₀) * (d' t₀ i₀ - d t₀ i₀) := by
    have h1 := hineq t₀ ⟨ht₀pos, ht₀.2⟩ i₀ hd_neg
    exact mul_pos (Real.exp_pos _) (by linarith)
  linarith

end Helpers

/-- **Global solution of the finite-type branching Riccati equation.** For a rate matrix `A`
on a nonempty finite state space, `γ > 0` and coordinatewise nonnegative `f`, the column-vector
IVP `u' = A *ᵥ u - (γ / 2) • u ^ 2`, `u 0 = f`, has a unique global `C¹` solution on
`[0, ∞)`, with coordinatewise squaring, and
`0 ≤ u t i ≤ (ctmcTransition A t *ᵥ f) i ≤ ‖f‖` for every `t ≥ 0` and `i`.
Here `‖f‖` is the finite function-space supremum norm. Solutions are represented on `ℝ`;
regularity, the derivative (including at zero), and uniqueness are required within `[0, ∞)`.

Source: [K. Fleischmann and J. M. Swart, *Trimmed trees and embedded particle systems* (§1.2,
equation (1.7), p. 5; §2.3.1, equation (2.43) and Lemmas 25–26, pp. 25–26 of the arXiv
reprint)][fleischmann2004trimmed], with `G = A`, `α = γ / 2`, and `β = 0`. Equation (1.7) is
the semilinear Cauchy problem solved here (on a finite set every vector lies in the generator
domain, so classical and mild solutions agree); equation (2.43) is its mild integral form; and
Lemmas 25–26 establish comparison, nonnegativity, and global nonexplosion with the norm bound
`‖f‖`, while the sharper pointwise upper bound `u t i ≤ (ctmcTransition A t *ᵥ f) i ≤ ‖f‖` is
derived directly from nonnegativity of `u` and positivity of `ctmcTransition A (t - s)` in the
integral form (2.43). -/
theorem finiteTypeBranchingRiccati_global_solution
    {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E]
    (A : Matrix E E ℝ) (hA : IsRateMatrix A)
    (γ : ℝ) (hγ : 0 < γ) (f : E → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∃ u : ℝ → E → ℝ,
      ContDiffOn ℝ 1 u (Set.Ici 0) ∧
      u 0 = f ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt u (A *ᵥ u t - (γ / 2) • (u t ^ 2)) (Set.Ici 0) t) ∧
      (∀ v : ℝ → E → ℝ,
        ContDiffOn ℝ 1 v (Set.Ici 0) → v 0 = f →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt v (A *ᵥ v t - (γ / 2) • (v t ^ 2)) (Set.Ici 0) t) →
        Set.EqOn v u (Set.Ici 0)) ∧
      ∀ t ∈ Set.Ici 0, ∀ i : E,
        0 ≤ u t i ∧
        u t i ≤ (ctmcTransition A t *ᵥ f) i ∧
        (ctmcTransition A t *ᵥ f) i ≤ ‖f‖ := by
  set M : ℝ := ‖f‖
  have hM : 0 ≤ M := norm_nonneg f
  let rhsC : (E → ℝ) → (E → ℝ) := fun w =>
    A *ᵥ w - (γ / 2) • fun i => (clamp0 M (w i)) ^ 2
  let linA : (E → ℝ) →L[ℝ] (E → ℝ) := (Matrix.mulVecLin A).toContinuousLinearMap
  have hlinA : ∃ KA : NNReal, LipschitzWith KA linA := ⟨‖linA‖₊, linA.lipschitzWith⟩
  obtain ⟨KA, hKA⟩ := hlinA
  let K : NNReal := KA + ⟨γ * M, by positivity⟩
  have hKlip : LipschitzWith K rhsC := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 : dist (A *ᵥ x) (A *ᵥ y) ≤ KA * dist x y := hKA.dist_le_mul x y
    have h2 : dist ((γ / 2) • fun i => (clamp0 M (x i)) ^ 2)
        ((γ / 2) • fun i => (clamp0 M (y i)) ^ 2) ≤ (γ * M) * dist x y := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (norm_sqClamp_sub_le hM x y) (by positivity)).trans_eq
        (by ring)
    have hsub : dist (rhsC x) (rhsC y) ≤ dist (A *ᵥ x) (A *ᵥ y) +
        dist ((γ / 2) • fun i => (clamp0 M (x i)) ^ 2)
          ((γ / 2) • fun i => (clamp0 M (y i)) ^ 2) := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      change ‖(A *ᵥ x - (γ / 2) • _) - (A *ᵥ y - (γ / 2) • _)‖ ≤ _
      rw [show (A *ᵥ x - (γ / 2) • fun i => (clamp0 M (x i)) ^ 2) -
          (A *ᵥ y - (γ / 2) • fun i => (clamp0 M (y i)) ^ 2) =
          (A *ᵥ x - A *ᵥ y) - ((γ / 2) • (fun i => (clamp0 M (x i)) ^ 2) -
          (γ / 2) • (fun i => (clamp0 M (y i)) ^ 2)) by abel]
      exact norm_sub_le _ _
    exact hsub.trans (by
      change _ ≤ (↑KA + γ * M) * dist x y
      linarith)
  have hcont : Continuous (fun p : ℝ × (E → ℝ) => rhsC p.2) :=
    hKlip.continuous.comp continuous_snd
  obtain ⟨u, ⟨hu0, hud⟩, _⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ w => rhsC w) 0 f K hcont (fun _ => hKlip)
  have hucont : Continuous u := continuous_iff_continuousAt.2 fun t => (hud t).continuousAt
  have hbounds : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : E,
      0 ≤ u t i ∧ u t i ≤ (ctmcTransition A t *ᵥ f) i ∧ (ctmcTransition A t *ᵥ f) i ≤ ‖f‖ := by
    intro t ht i
    have ht0 : (0 : ℝ) ≤ t := ht
    have hnn := nonneg_of_rate_ode A hA ht0 u (fun s => rhsC (u s)) hucont.continuousOn
      (by simpa [hu0] using hf) (fun s _ => hud s)
      (fun s _ j hj => by
        have hcl : clamp0 M (u s j) = 0 := by
          simp [clamp0, min_eq_right (hj.le.trans hM), max_eq_left hj.le]
        simp [rhsC, hcl])
      t ⟨ht0, le_rfl⟩ i
    let d : ℝ → E → ℝ := fun s => ctmcTransition A s *ᵥ f - u s
    let d' : ℝ → E → ℝ := fun s => A *ᵥ (ctmcTransition A s *ᵥ f) - rhsC (u s)
    have hdcont : Continuous d :=
      (continuous_iff_continuousAt.2 fun s => (ctmcTransition_mulVec_deriv A f s).continuousAt).sub
        hucont
    have hdderiv : ∀ s, HasDerivAt d (d' s) s := fun s =>
      (ctmcTransition_mulVec_deriv A f s).sub (hud s)
    have hup := nonneg_of_rate_ode A hA ht0 d d' hdcont.continuousOn
      (fun j => by simp [d, hu0]) (fun s _ => hdderiv s)
      (fun s _ j _ => by
        simp only [d, d', rhsC, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec_sub]
        have : 0 ≤ (γ / 2) * (clamp0 M (u s j)) ^ 2 := by positivity
        linarith)
      t ⟨ht0, le_rfl⟩ i
    have hle1 : u t i ≤ (ctmcTransition A t *ᵥ f) i := sub_nonneg.1 hup
    have hle2 : (ctmcTransition A t *ᵥ f) i ≤ ‖f‖ := ctmcTransition_mulVec_le_norm A hA f ht0 i
    exact ⟨hnn, hle1, hle2⟩
  have hurhs : ∀ t ∈ Set.Ici (0 : ℝ), rhsC (u t) = A *ᵥ u t - (γ / 2) • (u t ^ 2) := by
    intro t ht
    ext i
    obtain ⟨h0, h1, h2⟩ := hbounds t ht i
    have h2' : (ctmcTransition A t *ᵥ f) i ≤ M := h2
    simp [rhsC, clamp0_eq_self h0 (h1.trans h2')]
  refine ⟨u, ?_, hu0, ?_, ?_, hbounds⟩
  · have hc1 : ContDiff ℝ 1 u := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (hud t).differentiableAt, ?_⟩
      have hdrv : deriv u = fun t => rhsC (u t) := funext fun t => (hud t).deriv
      rw [hdrv]
      exact hKlip.continuous.comp hucont
    exact hc1.contDiffOn
  · intro t ht
    rw [← hurhs t ht]
    exact (hud t).hasDerivWithinAt
  · intro v hvC hv0 hvd t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    have hvc : ContinuousOn v (Set.Icc 0 t) :=
      hvC.continuousOn.mono Set.Icc_subset_Ici_self
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ s ∈ Set.Icc 0 t, ‖v s‖ ≤ B := by
      obtain ⟨s₀, -, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, ht0⟩⟩ hvc.norm
      exact ⟨‖v s₀‖, fun s hs => hs₀ hs⟩
    let R : ℝ := max (max B M) 0
    have hR0 : 0 ≤ R := le_max_right _ _
    let rhsU : (E → ℝ) → (E → ℝ) := fun w => A *ᵥ w - (γ / 2) • (w ^ 2)
    let KR : NNReal := KA + ⟨γ * R, by positivity⟩
    have hKRlip : LipschitzOnWith KR rhsU (Metric.closedBall 0 R) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hx hy
      have h1 : dist (A *ᵥ x) (A *ᵥ y) ≤ KA * dist x y := hKA.dist_le_mul x y
      have hsq : ‖x ^ 2 - y ^ 2‖ ≤ (2 * R) * dist x y := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hR0) dist_nonneg)]
        intro i
        change |(x i) ^ 2 - (y i) ^ 2| ≤ (2 * R) * dist x y
        rw [sq_sub_sq, abs_mul]
        have hxi : |x i| ≤ R := (norm_le_pi_norm x i).trans hx
        have hyi : |y i| ≤ R := (norm_le_pi_norm y i).trans hy
        have hsum : |x i + y i| ≤ 2 * R := (abs_add_le _ _).trans (by linarith)
        have hdiff : |x i - y i| ≤ dist x y := by
          simpa [Real.dist_eq, dist_eq_norm] using norm_le_pi_norm (x - y) i
        exact mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
      have h2 : dist ((γ / 2) • (x ^ 2)) ((γ / 2) • (y ^ 2)) ≤ (γ * R) * dist x y := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
      have hsub : dist (rhsU x) (rhsU y) ≤
          dist (A *ᵥ x) (A *ᵥ y) + dist ((γ / 2) • (x ^ 2)) ((γ / 2) • (y ^ 2)) := by
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
        change ‖(A *ᵥ x - (γ / 2) • (x ^ 2)) - (A *ᵥ y - (γ / 2) • (y ^ 2))‖ ≤ _
        rw [show (A *ᵥ x - (γ / 2) • (x ^ 2)) - (A *ᵥ y - (γ / 2) • (y ^ 2)) =
            (A *ᵥ x - A *ᵥ y) - ((γ / 2) • (x ^ 2) - (γ / 2) • (y ^ 2)) by abel]
        exact norm_sub_le _ _
      exact hsub.trans (by
        change _ ≤ (↑KA + γ * R) * dist x y
        linarith)
    have hus : ∀ s ∈ Set.Ico 0 t, u s ∈ Metric.closedBall 0 R := by
      intro s hs
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR0]
      intro i
      obtain ⟨h0, h1, h2⟩ := hbounds s hs.1 i
      rw [Real.norm_of_nonneg h0]
      have h2' : (ctmcTransition A s *ᵥ f) i ≤ M := h2
      exact (h1.trans h2').trans (le_trans (le_max_right B M) (le_max_left _ 0))
    have hvs : ∀ s ∈ Set.Ico 0 t, v s ∈ Metric.closedBall 0 R := by
      intro s hs
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hB s ⟨hs.1, hs.2.le⟩).trans (le_trans (le_max_left B M) (le_max_left _ 0))
    exact ODE_solution_unique_of_mem_Icc_right (fun _ _ => hKRlip) hvc
      (fun s hs => (hvd s hs.1).mono (Set.Ici_subset_Ici.2 hs.1)) hvs
      hucont.continuousOn (fun s hs =>
        (((hud s).hasDerivWithinAt).congr_deriv (hurhs s hs.1)).mono
          (Set.Ici_subset_Ici.2 hs.1)) hus
      (hv0.trans hu0.symm) ⟨ht0, le_rfl⟩

end WantedExt.Probability.FiniteTypeBranchingRiccatiWanted
