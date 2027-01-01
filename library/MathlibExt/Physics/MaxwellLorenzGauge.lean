/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The second Fréchet derivative reduction in `mixed` is adapted from
leanprover-community/physlib, revision 7d983883c51c3b2519026b9fff4a1d9d6bc44ad2,
Physlib/SpaceAndTime/SpaceTime/Derivatives.lean, `SpaceTime.deriv_commute`.
Copyright (c) 2024 Joseph Tooby-Smith. Released under the Apache 2.0 license.
Authors: Joseph Tooby-Smith.
-/

module

public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Physlib.SpaceAndTime.Time.Derivatives

/-!
# Maxwell's equations in the Lorenz gauge

For positive `c` and `ε₀`, jointly `C²` scalar and vector potentials define
`E = -∇φ - ∂ₜA` and `B = ∇ × A`, and these fields satisfy both homogeneous Maxwell equations
without a gauge assumption. Under the everywhere Lorenz condition, the equations with arbitrary
charge and current are equivalent to inhomogeneous wave equations for those potentials.
Every jointly `C³` scalar gauge function preserves the fields. Starting in the Lorenz gauge,
it preserves that condition everywhere exactly when it solves the homogeneous wave equation.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume II, New Millennium Edition, Basic Books, 2010, Section 18-6, Eqs. (18.16)–(18.26),
[free online edition](https://www.feynmanlectures.caltech.edu/II_18.html). Section 18-6 gives the
gauge transformation (18.20) and the Lorenz condition (18.23); it does not state the residual-gauge
equivalence, which follows by substituting the former into the latter.
-/

public section

namespace MathlibExt.Physics

private lemma space_slice {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {n : WithTop ℕ∞} (f : Time → Space 3 → M)
    (hf : ContDiff ℝ n (fun p : Time × Space 3 => f p.1 p.2)) (t : Time) :
    ContDiff ℝ n (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma time_slice {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {n : WithTop ℕ∞} (f : Time → Space 3 → M)
    (hf : ContDiff ℝ n (fun p : Time × Space 3 => f p.1 p.2)) (x : Space 3) :
    ContDiff ℝ n (fun t => f t x) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma time_eq {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (f : Time → Space 3 → M)
    (hf : Differentiable ℝ (fun p : Time × Space 3 => f p.1 p.2))
    (t : Time) (x : Space 3) :
    Time.deriv (fun s => f s x) t =
      fderiv ℝ (fun p : Time × Space 3 => f p.1 p.2) (t, x) (1, 0) := by
  rw [Time.deriv_eq]
  change fderiv ℝ ((fun p : Time × Space 3 => f p.1 p.2) ∘ fun s => (s, x)) t 1 = _
  rw [fderiv_comp t (hf _) (by fun_prop)]
  rw [(hasFDerivAt_prodMk_left t x).fderiv]
  rfl

private lemma space_eq {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (f : Time → Space 3 → M)
    (hf : Differentiable ℝ (fun p : Time × Space 3 => f p.1 p.2))
    (t : Time) (x : Space 3) (i : Fin 3) :
    Space.deriv i (f t) x =
      fderiv ℝ (fun p : Time × Space 3 => f p.1 p.2) (t, x) (0, Space.basis i) := by
  rw [Space.deriv_eq]
  change fderiv ℝ ((fun p : Time × Space 3 => f p.1 p.2) ∘ fun y => (t, y)) x
      (Space.basis i) = _
  rw [fderiv_comp x (hf _) (by fun_prop)]
  rw [(hasFDerivAt_prodMk_right t x).fderiv]
  rfl

private lemma smooth_time {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {n : WithTop ℕ∞} (f : Time → Space 3 → M)
    (hf : ContDiff ℝ (n + 1) (fun p : Time × Space 3 => f p.1 p.2)) :
    ContDiff ℝ n (fun p : Time × Space 3 => Time.deriv (fun s => f s p.2) p.1) := by
  have hd := hf.differentiable (by simp)
  simp_rw [time_eq f hd]
  exact (hf.fderiv_right (m := n) (by rfl)).clm_apply contDiff_const

private lemma smooth_space {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {n : WithTop ℕ∞} (f : Time → Space 3 → M)
    (hf : ContDiff ℝ (n + 1) (fun p : Time × Space 3 => f p.1 p.2)) (i : Fin 3) :
    ContDiff ℝ n (fun p : Time × Space 3 => Space.deriv i (f p.1) p.2) := by
  have hd := hf.differentiable (by simp)
  simp_rw [space_eq f hd]
  exact (hf.fderiv_right (m := n) (by rfl)).clm_apply contDiff_const

private lemma mixed {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (f : Time → Space 3 → M)
    (hf : ContDiff ℝ 2 (fun p : Time × Space 3 => f p.1 p.2))
    (t : Time) (x : Space 3) (i : Fin 3) :
    Space.deriv i (fun y => Time.deriv (fun s => f s y) t) x =
      Time.deriv (fun s => Space.deriv i (f s) x) t := by
  have hd := hf.differentiable (by norm_num)
  have ht := (smooth_time f (n := 1) hf).differentiable one_ne_zero
  have hx := (smooth_space f (n := 1) hf i).differentiable one_ne_zero
  rw [space_eq (fun t x => Time.deriv (fun s => f s x) t) ht,
    time_eq (fun t x => Space.deriv i (f t) x) hx]
  simp_rw [time_eq f hd, space_eq f hd]
  rw [fderiv_clm_apply, fderiv_clm_apply]
  · simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  all_goals fun_prop

private lemma smooth_grad {n : WithTop ℕ∞} (f : Time → Space 3 → ℝ)
    (hf : ContDiff ℝ (n + 1) (fun p : Time × Space 3 => f p.1 p.2)) :
    ContDiff ℝ n (fun p : Time × Space 3 => Space.grad (f p.1) p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  exact smooth_space f hf i

private lemma smooth_div {n : WithTop ℕ∞}
    (f : Time → Space 3 → EuclideanSpace ℝ (Fin 3))
    (hf : ContDiff ℝ (n + 1) (fun p : Time × Space 3 => f p.1 p.2)) :
    ContDiff ℝ n (fun p : Time × Space 3 => Space.div (f p.1) p.2) := by
  unfold Space.div
  apply ContDiff.sum
  intro i _
  exact smooth_space (fun t x => f t x i) (((contDiff_piLp 2).mp hf) i) i

private lemma smooth_curl {n : WithTop ℕ∞}
    (f : Time → Space 3 → EuclideanSpace ℝ (Fin 3))
    (hf : ContDiff ℝ (n + 1) (fun p : Time × Space 3 => f p.1 p.2)) :
    ContDiff ℝ n (fun p : Time × Space 3 => Space.curl (f p.1) p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  exact (smooth_space (fun t x => f t x (i + 2))
    (((contDiff_piLp 2).mp hf) (i + 2)) (i + 1)).sub
    (smooth_space (fun t x => f t x (i + 1))
      (((contDiff_piLp 2).mp hf) (i + 1)) (i + 2))

private lemma time_grad (f : Time → Space 3 → ℝ)
    (hf : ContDiff ℝ 2 (fun p : Time × Space 3 => f p.1 p.2)) (t : Time) (x : Space 3) :
    Space.grad (fun y => Time.deriv (fun s => f s y) t) x =
      Time.deriv (fun s => Space.grad (f s) x) t := by
  ext i
  rw [Space.grad_apply, ← Time.deriv_euclid
    ((time_slice _ (smooth_grad f (n := 1) hf) x).differentiable one_ne_zero)]
  exact mixed f hf t x i

private lemma time_div (f : Time → Space 3 → EuclideanSpace ℝ (Fin 3))
    (hf : ContDiff ℝ 2 (fun p : Time × Space 3 => f p.1 p.2)) (t : Time) (x : Space 3) :
    Space.div (fun y => Time.deriv (fun s => f s y) t) x =
      Time.deriv (fun s => Space.div (f s) x) t := by
  unfold Space.div
  simp_rw [← Time.deriv_euclid ((time_slice f hf _).differentiable (by norm_num))]
  rw [Time.deriv_eq, fderiv_fun_sum]
  · simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact mixed (fun t x => f t x i) (((contDiff_piLp 2).mp hf) i) t x i
  · intro i _
    exact ((time_slice _ (smooth_space (fun t x => f t x i) (n := 1)
      (((contDiff_piLp 2).mp hf) i) i) x).differentiable one_ne_zero) t

private lemma time_curl (f : Time → Space 3 → EuclideanSpace ℝ (Fin 3))
    (hf : ContDiff ℝ 2 (fun p : Time × Space 3 => f p.1 p.2)) (t : Time) (x : Space 3) :
    Space.curl (fun y => Time.deriv (fun s => f s y) t) x =
      Time.deriv (fun s => Space.curl (f s) x) t := by
  ext i
  rw [← Time.deriv_euclid
    ((time_slice _ (smooth_curl f (n := 1) hf) x).differentiable one_ne_zero)]
  change Space.deriv (i + 1) (fun y => Time.deriv (fun s => f s y) t (i + 2)) x -
      Space.deriv (i + 2) (fun y => Time.deriv (fun s => f s y) t (i + 1)) x =
    Time.deriv (fun s => Space.deriv (i + 1) (fun y => f s y (i + 2)) x -
      Space.deriv (i + 2) (fun y => f s y (i + 1)) x) t
  simp_rw [← Time.deriv_euclid ((time_slice f hf _).differentiable (by norm_num))]
  rw [Time.deriv_eq, fderiv_fun_sub]
  · simp only [sub_apply]
    congr 1
    · exact mixed (fun t x => f t x (i + 2)) (((contDiff_piLp 2).mp hf) (i + 2)) t x (i + 1)
    · exact mixed (fun t x => f t x (i + 1)) (((contDiff_piLp 2).mp hf) (i + 1)) t x (i + 2)
  · exact ((time_slice _ (smooth_space (fun t x => f t x (i + 2)) (n := 1)
      (((contDiff_piLp 2).mp hf) (i + 2)) (i + 1)) x).differentiable one_ne_zero) t
  · exact ((time_slice _ (smooth_space (fun t x => f t x (i + 1)) (n := 1)
      (((contDiff_piLp 2).mp hf) (i + 1)) (i + 2)) x).differentiable one_ne_zero) t

set_option backward.isDefEq.respectTransparency false in
/-- For positive `c` and `ε₀`, jointly `C²` scalar and vector potentials define
`E = -∇φ - ∂ₜA` and `B = ∇ × A`. These fields satisfy both homogeneous Maxwell equations
without a gauge assumption. Under the everywhere Lorenz condition
`div A + c⁻² ∂ₜφ = 0`, Gauss's law and the Ampère–Maxwell law are respectively equivalent,
at every point, to the scalar and vector inhomogeneous wave equations for the potentials.
The charge density `ρ` and current density `j` are arbitrary functions.

Every jointly `C³` scalar function `ψ` gives transformed potentials
`φ' = φ - ∂ₜψ` and `A' = A + ∇ψ` with the same electric and magnetic fields.
Starting with potentials in the Lorenz gauge, the transformed potentials are in that gauge
everywhere if and only if `Δψ - c⁻² ∂ₜ²ψ = 0` everywhere.

Here `Time` is identified with `ℝ` by `Time.toRealCLE`, and `Space 3` with `ℝ³` by its
Euclidean coordinates. The `ContDiff` hypotheses are on the product `Time × Space 3`,
so regularity is joint in time and space; spatial vectors lie in `EuclideanSpace ℝ (Fin 3)`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume II, New Millennium Edition, Basic Books, 2010, Section 18-6, Eqs. (18.16)–(18.26),
[free online edition](https://www.feynmanlectures.caltech.edu/II_18.html). Section 18-6 gives the
gauge transformation (18.20) and the Lorenz condition (18.23); it does not state the residual-gauge
equivalence, which follows by substituting the former into the latter. -/
public theorem maxwell_lorenzGauge_waveEquations
    (c ε₀ : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀)
    (φ : Time → Space 3 → ℝ)
    (A : Time → Space 3 → EuclideanSpace ℝ (Fin 3))
    (hφ : ContDiff ℝ 2 (fun p : Time × Space 3 => φ p.1 p.2))
    (hA : ContDiff ℝ 2 (fun p : Time × Space 3 => A p.1 p.2))
    (ρ : Time → Space 3 → ℝ)
    (j : Time → Space 3 → EuclideanSpace ℝ (Fin 3)) :
    let E : Time → Space 3 → EuclideanSpace ℝ (Fin 3) := fun t x =>
      -Space.grad (φ t) x - Time.deriv (fun s => A s x) t
    let B : Time → Space 3 → EuclideanSpace ℝ (Fin 3) := fun t x => Space.curl (A t) x
    let Lorenz : (Time → Space 3 → ℝ) →
        (Time → Space 3 → EuclideanSpace ℝ (Fin 3)) → Prop := fun f V =>
      ∀ t x, Space.div (V t) x + (c ^ 2)⁻¹ * Time.deriv (fun s => f s x) t = 0
    (∀ t x, Space.div (B t) x = 0) ∧
    (∀ t x, Space.curl (E t) x = -Time.deriv (fun s => B s x) t) ∧
    (Lorenz φ A → ∀ t x,
      (Space.div (E t) x = ρ t x / ε₀ ↔
        Space.laplacian (φ t) x - (c ^ 2)⁻¹ *
          Time.deriv (Time.deriv (fun s => φ s x)) t = -(ρ t x / ε₀)) ∧
      ((c ^ 2) • Space.curl (B t) x - Time.deriv (fun s => E s x) t =
          ε₀⁻¹ • j t x ↔
        Space.laplacianVec (A t) x - (c ^ 2)⁻¹ •
          Time.deriv (Time.deriv (fun s => A s x)) t =
            -(ε₀ * c ^ 2)⁻¹ • j t x)) ∧
    ∀ (ψ : Time → Space 3 → ℝ),
      ContDiff ℝ 3 (fun p : Time × Space 3 => ψ p.1 p.2) →
      let φ' : Time → Space 3 → ℝ := fun t x => φ t x - Time.deriv (fun s => ψ s x) t
      let A' : Time → Space 3 → EuclideanSpace ℝ (Fin 3) := fun t x =>
        A t x + Space.grad (ψ t) x
      (∀ t x, -Space.grad (φ' t) x - Time.deriv (fun s => A' s x) t = E t x) ∧
      (∀ t x, Space.curl (A' t) x = B t x) ∧
      (Lorenz φ A → (Lorenz φ' A' ↔
        ∀ t x, Space.laplacian (ψ t) x - (c ^ 2)⁻¹ *
          Time.deriv (Time.deriv (fun s => ψ s x)) t = 0))
    := by
  dsimp only
  have hφs := fun t => space_slice φ hφ t
  have hAs := fun t => space_slice A hA t
  have hφt := fun x => time_slice φ hφ x
  have hAt := fun x => time_slice A hA x
  have hgφ := smooth_grad φ (n := 1) hφ
  have htφ := smooth_time φ (n := 1) hφ
  have htA := smooth_time A (n := 1) hA
  have hdA := smooth_div A (n := 1) hA
  have hgφs := fun t =>
    (space_slice (fun t x => Space.grad (φ t) x) hgφ t).differentiable one_ne_zero
  have htAs := fun t =>
    (space_slice (fun t x => Time.deriv (fun u => A u x) t) htA t).differentiable one_ne_zero
  have hgφt := fun x =>
    (time_slice (fun t x => Space.grad (φ t) x) hgφ x).differentiable one_ne_zero
  have htAt := fun x =>
    (time_slice (fun t x => Time.deriv (fun u => A u x) t) htA x).differentiable one_ne_zero
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt hc)
  have hcancel : c ^ 2 * (c ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hc2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t x
    exact congrFun (Space.div_of_curl_eq_zero (A t) (hAs t)) x
  · intro t x
    change Space.curl (-Space.grad (φ t) - fun y => Time.deriv (fun s => A s y) t) x = _
    rw [Space.curl_sub _ _ (hgφs t).neg (htAs t),
      Space.curl_neg _ (hgφs t), Space.curl_of_grad_eq_zero _ (hφs t)]
    simp only [Pi.sub_apply, Pi.zero_apply, neg_zero, zero_sub]
    rw [time_curl A hA]
  · intro hL t x
    have hLt : Time.deriv (fun s => Space.div (A s) x +
        (c ^ 2)⁻¹ * Time.deriv (fun u => φ u x) s) t = 0 := by
      have heq : (fun s => Space.div (A s) x +
          (c ^ 2)⁻¹ * Time.deriv (fun u => φ u x) s) = fun _ => 0 :=
        funext (fun s => hL s x)
      rw [heq]
      simp [Time.deriv]
    rw [Time.deriv_add _ _
      ((time_slice (fun t x => Space.div (A t) x) hdA x).differentiable one_ne_zero t)
      (((time_slice (fun t x => Time.deriv (fun u => φ u x) t) htφ x).differentiable
        one_ne_zero t).const_mul _)] at hLt
    have hmul : Time.deriv (fun s => (c ^ 2)⁻¹ * Time.deriv (fun u => φ u x) s) t =
        (c ^ 2)⁻¹ * Time.deriv (Time.deriv (fun s => φ s x)) t := by
      rw [Time.deriv_eq, fderiv_const_mul
        ((time_slice (fun t x => Time.deriv (fun u => φ u x) t) htφ x).differentiable
          one_ne_zero t)]
      rfl
    rw [hmul] at hLt
    have hLs : Space.grad (fun y => Space.div (A t) y +
        (c ^ 2)⁻¹ * Time.deriv (fun s => φ s y) t) x = 0 := by
      have heq : (fun y => Space.div (A t) y +
          (c ^ 2)⁻¹ * Time.deriv (fun s => φ s y) t) = fun _ => 0 :=
        funext (fun y => hL t y)
      rw [heq, Space.grad_const]
      rfl
    change Space.grad (Space.div (A t) +
      (c ^ 2)⁻¹ • fun y => Time.deriv (fun s => φ s y) t) x = 0 at hLs
    rw [Space.grad_add _ _
      ((space_slice (fun t x => Space.div (A t) x) hdA t).differentiable one_ne_zero)
      (((space_slice (fun t x => Time.deriv (fun u => φ u x) t) htφ t).differentiable
        one_ne_zero).const_smul _),
      Space.grad_smul _ _
        ((space_slice (fun t x => Time.deriv (fun u => φ u x) t) htφ t).differentiable
          one_ne_zero)] at hLs
    simp only [Pi.add_apply, Pi.smul_apply] at hLs
    have hgrad : Space.grad (Space.div (A t)) x =
        -(c ^ 2)⁻¹ • Time.deriv (fun s => Space.grad (φ s) x) t := by
      rw [← time_grad φ hφ]
      simpa only [neg_smul] using eq_neg_of_add_eq_zero_left hLs
    have hdiv : Space.div (fun y => -Space.grad (φ t) y -
        Time.deriv (fun s => A s y) t) x = -Space.laplacian (φ t) x -
        Time.deriv (fun s => Space.div (A s) x) t := by
      have heq : (fun y => -Space.grad (φ t) y - Time.deriv (fun s => A s y) t) =
          (-1 : ℝ) • (Space.grad (φ t) + fun y => Time.deriv (fun s => A s y) t) := by
        funext y
        simp only [Pi.smul_apply, Pi.add_apply, neg_one_smul]
        module
      rw [heq, Space.div_smul _ _ ((hgφs t).add (htAs t)),
        Space.div_add _ _ (hgφs t) (htAs t)]
      simp only [Pi.smul_apply, Pi.add_apply, neg_one_smul]
      rw [time_div A hA]
      change -(Space.laplacian (φ t) x + _) = _
      module
    have hdtE : Time.deriv (fun s => -Space.grad (φ s) x -
        Time.deriv (fun u => A u x) s) t =
        -Time.deriv (fun s => Space.grad (φ s) x) t -
          Time.deriv (Time.deriv (fun s => A s x)) t := by
      have hn : DifferentiableAt ℝ (fun s => -Space.grad (φ s) x) t := by
        exact (hgφt x t).neg
      rw [Time.deriv_eq, fderiv_fun_sub hn (htAt x t), fderiv_fun_neg]
      rfl
    constructor
    · rw [hdiv, ← neg_div, eq_div_iff (ne_of_gt hε₀), eq_div_iff (ne_of_gt hε₀)]
      have hLtε := congrArg (fun z => z * ε₀) hLt
      constructor <;> intro h <;> nlinarith only [h, hLtε]
    · rw [congrFun (Space.curl_of_curl (A t) (hAs t)) x]
      simp only [Pi.sub_apply]
      rw [hgrad, hdtE]
      have halg : (c ^ 2) •
          (-(c ^ 2)⁻¹ • Time.deriv (fun s => Space.grad (φ s) x) t -
            Space.laplacianVec (A t) x) -
          (-Time.deriv (fun s => Space.grad (φ s) x) t -
            Time.deriv (Time.deriv (fun s => A s x)) t) =
          -(c ^ 2) • (Space.laplacianVec (A t) x - (c ^ 2)⁻¹ •
            Time.deriv (Time.deriv (fun s => A s x)) t) := by
        ext i
        simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
        field_simp
        ring
      rw [halg]
      constructor
      · intro h
        have he := congrArg (fun v => -(c ^ 2)⁻¹ • v) h
        simpa [smul_smul, hcancel, inv_mul_cancel₀ hc2, mul_inv_rev, mul_comm] using he
      · intro h
        rw [h]
        simp [smul_smul, mul_inv_rev, hc2, mul_comm]
  · intro ψ hψ
    have hψ2 : ContDiff ℝ 2 (fun p : Time × Space 3 => ψ p.1 p.2) :=
      hψ.of_le (by norm_num)
    have hψs := fun t => space_slice ψ hψ2 t
    have htψ := smooth_time ψ (n := 2) hψ
    have hgψ := smooth_grad ψ (n := 2) hψ
    have htψs := fun t =>
      (space_slice (fun t x => Time.deriv (fun u => ψ u x) t) htψ t).differentiable (by norm_num)
    have hgψs := fun t =>
      (space_slice (fun t x => Space.grad (ψ t) x) hgψ t).differentiable (by norm_num)
    have hgψt := fun x =>
      (time_slice (fun t x => Space.grad (ψ t) x) hgψ x).differentiable (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · intro t x
      change -Space.grad (φ t - fun y => Time.deriv (fun s => ψ s y) t) x -
        Time.deriv (fun s => A s x + Space.grad (ψ s) x) t = _
      rw [sub_eq_add_neg (φ t) (fun y => Time.deriv (fun s => ψ s y) t),
        Space.grad_add _ _ ((hφs t).differentiable (by norm_num))
        (htψs t).neg, Space.grad_neg,
        Time.deriv_add _ _ ((hAt x).differentiable (by norm_num) t) (hgψt x t)]
      simp only [Pi.add_apply, Pi.neg_apply]
      rw [time_grad ψ hψ2]
      module
    · intro t x
      change Space.curl (A t + Space.grad (ψ t)) x = _
      rw [Space.curl_add _ _ ((hAs t).differentiable (by norm_num)) (hgψs t),
        Space.curl_of_grad_eq_zero _ (hψs t)]
      simp
    · intro hL
      have hres (t : Time) (x : Space 3) :
          Space.div (fun y => A t y + Space.grad (ψ t) y) x +
            (c ^ 2)⁻¹ * Time.deriv
              (fun s => φ s x - Time.deriv (fun u => ψ u x) s) t =
          Space.laplacian (ψ t) x - (c ^ 2)⁻¹ *
            Time.deriv (Time.deriv (fun s => ψ s x)) t := by
        change Space.div (A t + Space.grad (ψ t)) x + _ = _
        rw [Space.div_add _ _ ((hAs t).differentiable (by norm_num)) (hgψs t)]
        simp only [Pi.add_apply]
        rw [Time.deriv_eq, fderiv_fun_sub ((hφt x).differentiable (by norm_num) t)
          ((time_slice (fun t x => Time.deriv (fun u => ψ u x) t) htψ x).differentiable
            (by norm_num) t)]
        change Space.div (A t) x + Space.laplacian (ψ t) x +
          (c ^ 2)⁻¹ * (Time.deriv (fun s => φ s x) t -
            Time.deriv (Time.deriv (fun s => ψ s x)) t) = _
        have h := hL t x
        linarith
      constructor
      · intro h t x
        rw [← hres t x]
        exact h t x
      · intro h t x
        rw [hres t x]
        exact h t x

end MathlibExt.Physics
