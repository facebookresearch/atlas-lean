/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.AbsorptionProbability
public import Mathlib.Analysis.Asymptotics.Defs
import MathlibExt.Analysis.Asymptotics.SecondOrderExpansion
import MathlibExt.Analysis.Matrix.DeterminantDerivative
import MathlibExt.Probability.MarkovChain.AbsorptionDerivative
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Poisson equations and second-order expansions of absorption probabilities

Let `P` be a stochastic matrix on a finite state space `X` and `B` a set of states that every state
outside `B` reaches with positive probability. For a source `s : X → ℝ` and boundary values
`g : X → ℝ`, the Poisson equations `M(x) = s(x) + ∑_y P(x, y) M(y)` for `x ∉ B`, with `M = g` on
`B`, have exactly one solution (`Matrix.existsUnique_poisson`). For `s = 0` this is the uniqueness
of harmonic functions with given boundary values, `Matrix.eq_of_harmonic`; existence follows because
the linear map behind the equations is injective on a finite-dimensional space.

Let now `t ↦ P t` be a family of stochastic matrices, `B` absorbing under every `P t`, `z ∈ B`, and
`h_t(x) = lim_{n → ∞} (P t)ⁿ(x, z)` the probability that the chain with transition matrix `P t`
started at `x` is absorbed at `z`. If the entries of `P t` have a second-order expansion
`P t = P t₀ + (t - t₀) P' + O((t - t₀)²)` at `t₀` and the hypotheses hold near `t₀`, then so do the
absorption probabilities: `h_t = h_{t₀} + (t - t₀) h' + O((t - t₀)²)`, where `h'` vanishes on `B`
and solves `h'(x) = ∑_y P'(x, y) h_{t₀}(y) + ∑_y P_{t₀}(x, y) h'(y)` outside `B`
(`Matrix.isBigO_limUnder_pow_apply_sub_sub`).

## Main results

* `Matrix.existsUnique_poisson`: existence and uniqueness of solutions of the Poisson equations.
* `Matrix.isBigO_limUnder_pow_apply_sub_sub`: the second-order expansion of absorption
  probabilities in a parameter.

## Implementation notes

The difference `R_t = h_t - h_{t₀} - (t - t₀) h'` solves the Poisson equations of `P t` with a
source of order `(t - t₀)²` and vanishes on `B`. The solution of these equations is the product of
the inverse of a matrix whose entries are entries of `P t` with the source, and by the adjugate
formula for the inverse (`Matrix.inv_def`) its entries are continuous at `t₀`, hence bounded near
`t₀`.

## References

* D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American
  Mathematical Society (2017), Section 9.2 (absorption probabilities and the first-step
  equations).
-/

@[expose] public section

open Finset Filter Topology Asymptotics

namespace Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Poisson equations with a reachable boundary.** Let $P$ be a stochastic matrix on a finite
state space $X$ and $B$ a set of states such that every state outside $B$ reaches $B$
($P^n(x, b) > 0$ for some $n \in \mathbb{N}$ and $b \in B$). Then for every source
$s : X \to \mathbb{R}$ and boundary values $g : X \to \mathbb{R}$ there is exactly one
$M : X \to \mathbb{R}$ with $M(x) = s(x) + \sum_y P(x, y) M(y)$ for every $x \notin B$ and
$M(b) = g(b)$ for every $b \in B$.

Source: derived here. -/
theorem existsUnique_poisson {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) {B : Set X}
    (hB : ∀ x ∉ B, ∃ n, ∃ b ∈ B, 0 < (P ^ n) x b) (s g : X → ℝ) :
    ∃! M : X → ℝ, (∀ x ∉ B, M x = s x + ∑ y, P x y * M y) ∧ ∀ b ∈ B, M b = g b := by
  classical
  -- the linear map `M ↦ (M on B, M - P M outside B)`
  let L : (X → ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun M x => if x ∈ B then M x else M x - ∑ y, P x y * M y
      map_add' := fun M M' => by
        funext x
        by_cases hx : x ∈ B
        · simp [hx]
        · simp only [hx, ite_false, Pi.add_apply, mul_add, sum_add_distrib]
          ring
      map_smul' := fun c M => by
        funext x
        by_cases hx : x ∈ B
        · simp [hx]
        · simp only [hx, ite_false, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub,
            mul_sum]
          congr 1
          exact sum_congr rfl fun y _ => by ring }
  have hL : ∀ M x, L M x = if x ∈ B then M x else M x - ∑ y, P x y * M y := fun _ _ => rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro M hM
    have hz : ∀ x, L M x = 0 := fun x => congrFun hM x
    have hMB : ∀ b ∈ B, M b = 0 := fun b hb => by
      have := hz b
      rwa [hL, ite_eq_left hb] at this
    have hharm : ∀ x ∉ B, M x = ∑ y, P x y * M y := fun x hx => by
      have := hz x
      rw [hL, ite_eq_right hx] at this
      linarith
    funext x
    exact eq_of_harmonic hP hB hharm (g := fun _ => 0) (fun _ _ => by simp) hMB x
  have hsol : ∀ M, ((∀ x ∉ B, M x = s x + ∑ y, P x y * M y) ∧ ∀ b ∈ B, M b = g b) ↔
      L M = fun x => if x ∈ B then g x else s x := by
    intro M
    constructor
    · rintro ⟨h1, h2⟩
      funext x
      rw [hL]
      by_cases hx : x ∈ B
      · rw [ite_eq_left hx, ite_eq_left hx, h2 x hx]
      · rw [ite_eq_right hx, ite_eq_right hx, h1 x hx]
        ring
    · intro h
      refine ⟨fun x hx => ?_, fun b hb => ?_⟩
      · have := congrFun h x
        rw [hL, ite_eq_right hx, ite_eq_right hx] at this
        linarith
      · have := congrFun h b
        rwa [hL, ite_eq_left hb, ite_eq_left hb] at this
  obtain ⟨M, hM⟩ := (LinearMap.injective_iff_surjective.1 hinj) fun x => if x ∈ B then g x else s x
  exact ⟨M, (hsol M).2 hM, fun M' hM' => hinj (((hsol M').1 hM').trans hM.symm)⟩

/-- **Second-order expansion of absorption probabilities in a parameter.** Let $t \mapsto P_t$ be
a family of real matrices indexed by a finite state space $X$, $B$ a set of states, $z \in B$ and
$t_0 \in \mathbb{R}$, such that for every $t$ near $t_0$ the matrix $P_t$ is stochastic, every
$b \in B$ is absorbing ($P_t(b, b) = 1$), and every state $x \notin B$ reaches $B$
($P_t^n(x, b) > 0$ for some $n \in \mathbb{N}$ and $b \in B$). Let
$h_t(x) = \lim_{n \to \infty} P_t^n(x, z)$, and suppose that every entry has the expansion
$P_t(x, y) = P_{t_0}(x, y) + (t - t_0) P'(x, y) + O((t - t_0)^2)$ as $t \to t_0$. Let
$h' : X \to \mathbb{R}$ vanish on $B$ and satisfy
$h'(x) = \sum_y P'(x, y) h_{t_0}(y) + \sum_y P_{t_0}(x, y) h'(y)$ for every $x \notin B$. Then
$h_t(x) = h_{t_0}(x) + (t - t_0) h'(x) + O((t - t_0)^2)$ as $t \to t_0$, for every state $x$.

Source: derived here. -/
theorem isBigO_limUnder_pow_apply_sub_sub {P : ℝ → Matrix X X ℝ} {t₀ : ℝ} {B : Set X} {z : X}
    (hz : z ∈ B)
    (hev : ∀ᶠ t in 𝓝 t₀, P t ∈ rowStochastic ℝ X ∧ (∀ b ∈ B, P t b b = 1) ∧
      ∀ x ∉ B, ∃ n, ∃ b ∈ B, 0 < (P t ^ n) x b)
    {P' : Matrix X X ℝ}
    (hP' : ∀ x y, (fun t => P t x y - P t₀ x y - (t - t₀) * P' x y) =O[𝓝 t₀]
      fun t => (t - t₀) ^ 2)
    {h' : X → ℝ} (hh'B : ∀ b ∈ B, h' b = 0)
    (hh' : ∀ x ∉ B, h' x = ∑ y, P' x y * (limUnder atTop fun n => (P t₀ ^ n) y z) +
      ∑ y, P t₀ x y * h' y) (x : X) :
    (fun t => (limUnder atTop fun n => (P t ^ n) x z) - (limUnder atTop fun n => (P t₀ ^ n) x z) -
      (t - t₀) * h' x) =O[𝓝 t₀] fun t => (t - t₀) ^ 2 := by
  classical
  set hf : ℝ → X → ℝ := fun t y => limUnder atTop fun n => (P t ^ n) y z with hhf
  -- on `B`, the absorption probabilities are the indicator of `z`
  have hB1 : ∀ t, P t ∈ rowStochastic ℝ X → (∀ b ∈ B, P t b b = 1) →
      ∀ b ∈ B, hf t b = if b = z then 1 else 0 := by
    intro t hP habs b hb
    by_cases hbz : b = z
    · subst hbz
      simp only [hhf, ite_true]
      exact limUnder_pow_apply_self_of_absorbing hP (habs b hb)
    · simp only [hhf, hbz, ite_false]
      exact limUnder_pow_apply_eq_zero_of_absorbing hP (habs b hb) hbz
  have h₀ := hev.self_of_nhds
  -- the expansion makes the entries differentiable at `t₀`
  have hderiv : ∀ x y, HasDerivAt (fun t => P t x y) (P' x y) t₀ := fun x y =>
    (hasDerivAt_of_isBigO_sub_sub_sq (hP' x y)).2
  -- the residual and its source
  set R : ℝ → X → ℝ := fun t y => hf t y - hf t₀ y - (t - t₀) * h' y with hR
  set σ : ℝ → X → ℝ := fun t y => if y ∈ B then 0 else
    (∑ w, (P t y w - P t₀ y w - (t - t₀) * P' y w) * hf t₀ w) +
      (t - t₀) * ∑ w, (P t y w - P t₀ y w) * h' w with hσ
  -- at every good `t`, the residual solves the absorption system with source `σ t`
  have hsys : ∀ t, (P t ∈ rowStochastic ℝ X ∧ (∀ b ∈ B, P t b b = 1) ∧
      ∀ x ∉ B, ∃ n, ∃ b ∈ B, 0 < (P t ^ n) x b) →
      absorptionSystem B (P t) *ᵥ R t = σ t := by
    rintro t ⟨hP, habs, -⟩
    have hRB : ∀ b ∈ B, R t b = 0 := fun b hb => by
      simp only [hR, hB1 t hP habs b hb, hB1 t₀ h₀.1 h₀.2.1 b hb, hh'B b hb]
      ring
    funext y
    rw [absorptionSystem_mulVec B (P t) hRB]
    by_cases hy : y ∈ B
    · simp only [hy, ite_true, hσ, hRB y hy]
    · rw [ite_eq_right hy]
      have hft : hf t y = ∑ w, P t y w * hf t w :=
        limUnder_pow_apply_eq_sum_of_absorbing hP (habs z hz) y
      have hft₀ : hf t₀ y = ∑ w, P t₀ y w * hf t₀ w :=
        limUnder_pow_apply_eq_sum_of_absorbing h₀.1 (h₀.2.1 z hz) y
      have hh'y : h' y = ∑ w, P' y w * hf t₀ w + ∑ w, P t₀ y w * h' w := hh' y hy
      have e1 : ∑ w, P t y w * R t w = (∑ w, P t y w * hf t w) - (∑ w, P t y w * hf t₀ w) -
          (t - t₀) * ∑ w, P t y w * h' w := by
        simp only [hR, mul_sub, sum_sub_distrib, mul_sum]
        congr 1
        exact sum_congr rfl fun w _ => by ring
      have e2 : σ t y = ((∑ w, P t y w * hf t₀ w) - (∑ w, P t₀ y w * hf t₀ w) -
          (t - t₀) * ∑ w, P' y w * hf t₀ w) +
          (t - t₀) * ((∑ w, P t y w * h' w) - ∑ w, P t₀ y w * h' w) := by
        have s1 : ∑ w, (P t y w - P t₀ y w - (t - t₀) * P' y w) * hf t₀ w =
            (∑ w, P t y w * hf t₀ w) - (∑ w, P t₀ y w * hf t₀ w) -
              (t - t₀) * ∑ w, P' y w * hf t₀ w := by
          rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun w _ => by ring
        have s2 : ∑ w, (P t y w - P t₀ y w) * h' w =
            (∑ w, P t y w * h' w) - ∑ w, P t₀ y w * h' w := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun w _ => by ring
        simp only [hσ, hy, ite_false]
        rw [s1, s2]
      rw [e1, e2]
      simp only [hR]
      linear_combination hft - hft₀ - (t - t₀) * hh'y
  -- the entries of the inverse of the absorption system are bounded near `t₀`
  set Inv : ℝ → X → X → ℝ := fun t y w =>
    ((absorptionSystem B (P t)).det)⁻¹ * (absorptionSystem B (P t)).adjugate y w with hInv
  have hAd : ∀ y w, DifferentiableAt ℝ (fun t => absorptionSystem B (P t) y w) t₀ := by
    intro y w
    by_cases hy : y ∈ B
    · simp only [absorptionSystem, hy, ite_true]
      exact differentiableAt_const _
    · by_cases hw : w ∈ B
      · simp only [absorptionSystem, hy, hw, ite_true, ite_false]
        exact differentiableAt_const _
      · simp only [absorptionSystem, hy, hw, ite_false]
        exact (differentiableAt_const _).sub (hderiv y w).differentiableAt
  have hdet₀ := det_absorptionSystem_ne_zero h₀.1 h₀.2.2
  have hInvO : ∀ y w, (fun t => Inv t y w) =O[𝓝 t₀] fun _ => (1 : ℝ) := by
    intro y w
    have hadj : DifferentiableAt ℝ (fun t => (absorptionSystem B (P t)).adjugate y w) t₀ := by
      simp only [adjugate_apply]
      refine DifferentiableAt.matrix_det fun i j => ?_
      simp only [updateRow_apply]
      by_cases hi : i = w
      · simp only [hi, ite_true]
        exact differentiableAt_const _
      · simp only [hi, ite_false]
        exact hAd i j
    have hc : ContinuousAt (fun t => Inv t y w) t₀ :=
      (((DifferentiableAt.matrix_det hAd).inv hdet₀).mul hadj).continuousAt
    exact hc.tendsto.isBigO_one ℝ
  -- the source is of order `(t - t₀)²`
  have hlin : ∀ y w, (fun t => P t y w - P t₀ y w) =O[𝓝 t₀] fun t => t - t₀ := by
    intro y w
    have h1 : (fun t => (t - t₀) ^ 2) =O[𝓝 t₀] fun t => t - t₀ := by
      have := (isLittleO_pow_sub_sub (E' := ℝ) t₀ one_lt_two).isBigO
      simpa [Real.norm_eq_abs, sq_abs] using this
    have h2 : (fun t => (t - t₀) * P' y w) =O[𝓝 t₀] fun t => t - t₀ :=
      ((isBigO_refl (fun t => t - t₀) _).const_mul_left (P' y w)).congr_left fun t => mul_comm _ _
    refine (((hP' y w).trans h1).add h2).congr_left fun t => ?_
    ring
  have hσO : ∀ y, (fun t => σ t y) =O[𝓝 t₀] fun t => (t - t₀) ^ 2 := by
    intro y
    by_cases hy : y ∈ B
    · simp only [hσ, hy, ite_true]
      exact isBigO_zero _ _
    · simp only [hσ, hy, ite_false]
      refine IsBigO.add (IsBigO.fun_sum fun w _ =>
        ((hP' y w).const_mul_left (hf t₀ w)).congr_left fun t => mul_comm _ _) ?_
      have hsum : (fun t => ∑ w, (P t y w - P t₀ y w) * h' w) =O[𝓝 t₀] fun t => t - t₀ :=
        IsBigO.fun_sum fun w _ =>
          ((hlin y w).const_mul_left (h' w)).congr_left fun t => mul_comm _ _
      have := (isBigO_refl (fun t => t - t₀) (𝓝 t₀)).mul hsum
      simpa [sq] using this
  -- the residual is the inverse applied to the source
  have hRinv : ∀ᶠ t in 𝓝 t₀, R t x = ∑ w, Inv t x w * σ t w := by
    filter_upwards [hev] with t ht
    have hdet := det_absorptionSystem_ne_zero ht.1 ht.2.2
    have hunit : IsUnit (absorptionSystem B (P t)).det := isUnit_iff_ne_zero.mpr hdet
    have hR' : R t = (absorptionSystem B (P t))⁻¹ *ᵥ σ t := by
      rw [← hsys t ht, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec]
    rw [hR']
    simp only [hInv, mulVec, dotProduct, inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
      smul_eq_mul]
  have hsumO : (fun t => ∑ w, Inv t x w * σ t w) =O[𝓝 t₀] fun t => (t - t₀) ^ 2 :=
    IsBigO.fun_sum fun w _ => by simpa using (hInvO x w).mul (hσO w)
  exact hsumO.congr' (hRinv.mono fun t ht => ht.symm) EventuallyEq.rfl

end Matrix
