/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationDynamics.FemaleHarvestingMaleStocking
import MathlibExt.Analysis.ODE.HopfBifurcationFinThree
import MathlibExt.LinearAlgebra.Matrix.RouthHurwitzFinThree
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# Hopf bifurcation in the stocking rate for the FHMS model with a weak Allee effect

For the FHMS mating model with a weak Allee effect (`alleeField`), take the stocking rate `s` as a
parameter and a branch `s ↦ E(s)` of equilibria, continuous at `s₀`. If the Jacobian matrix
`J(s) = alleeJacobian r α h s (E s)` has zero trace and positive determinant at `s₀`, and its trace
has a nonzero derivative at `s₀`, then periodic orbits exist: for parameters arbitrarily close to
`s₀` there are nonconstant periodic solutions, with periods near `2π / √(det J(s₀))`, that stay
arbitrarily close to `E(s₀)`.

## Main results

* `alleeField_hopf`: for all real `r`, `α` and `h`, the Hopf bifurcation of the weak-Allee FHMS
  model in the stocking rate.

## Implementation notes

The conclusion is the existence of the bifurcating periodic orbits: neither the side of `s₀` on
which they occur nor their stability is determined.

## References

* [E. Takyi, J. Bhattacharyya, R. D. Parshad and M. A. Beauregard, *Mimicking the TYC strategy:
  Weak Allee effects, and a nonhyperbolic extinction boundary*][takyi2020mimicking]: Lemma 10
  (§3.1) and its proof (App. B.3).
-/

public section

open Set Filter Topology Matrix

namespace Domains.Biology.PopulationDynamics.FemaleHarvestingMaleStocking

-- A product whose first factor vanishes at `x` and is differentiable there, while the second is
-- continuous there, has the derivative `u'(x) v(x)` at `x`.
private theorem hasDerivAt_mul_of_eq_zero {u v : ℝ → ℝ} {u' x : ℝ} (hu : HasDerivAt u u' x)
    (hux : u x = 0) (hv : ContinuousAt v x) : HasDerivAt (fun y => u y * v y) (u' * v x) x := by
  rw [hasDerivAt_iff_tendsto_slope] at hu ⊢
  refine (hu.mul (hv.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [slope_def_field, hux, sub_zero, zero_mul]
  ring

-- The characteristic polynomial of `diag(A, -1)` for a `2 × 2` matrix `A`.
private theorem charpoly_coeff_block (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (!![A 0 0, A 0 1, 0; A 1 0, A 1 1, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ).charpoly.coeff 2 =
        1 - A.trace ∧
      (!![A 0 0, A 0 1, 0; A 1 0, A 1 1, 0; 0, 0, -1] :
        Matrix (Fin 3) (Fin 3) ℝ).charpoly.coeff 1 = A.det - A.trace ∧
      (!![A 0 0, A 0 1, 0; A 1 0, A 1 1, 0; 0, 0, -1] :
        Matrix (Fin 3) (Fin 3) ℝ).charpoly.coeff 0 = A.det := by
  obtain ⟨h2, h1, h0⟩ := Matrix.charpoly_coeff_fin_three
    (!![A 0 0, A 0 1, 0; A 1 0, A 1 1, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ)
  rw [h2, h1, h0]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.trace_fin_three, Matrix.det_fin_three, Matrix.trace_fin_two,
      Matrix.det_fin_two] <;> ring

-- A solution of `w' = -w` on `ℝ` with period `T > 0` vanishes.
private theorem eq_zero_of_periodic {w : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hw : ∀ t, HasDerivAt w (-w t) t) (hper : ∀ t, w (t + T) = w t) (t : ℝ) : w t = 0 := by
  have hconst : ∀ t, w t * Real.exp t = w 0 := by
    intro t
    have hd : ∀ y, HasDerivAt (fun y => w y * Real.exp y) 0 y := fun y =>
      ((hw y).mul (Real.hasDerivAt_exp y)).congr_deriv (by ring)
    have := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
      (fun y => (hd y).deriv) t 0
    simpa using this
  have h0 : w 0 = 0 := by
    have h1 := hconst T
    have h2 : w T = w 0 := by simpa using hper 0
    rw [h2] at h1
    have h3 : w 0 * (Real.exp T - 1) = 0 := by linarith
    have h4 : Real.exp T - 1 ≠ 0 := by
      have := Real.add_one_lt_exp hT.ne'
      linarith
    exact (mul_eq_zero.1 h3).resolve_right h4
  have := hconst t
  rw [h0] at this
  exact (mul_eq_zero.1 this).resolve_right (Real.exp_pos t).ne'

/-- **Hopf bifurcation in the stocking rate for the FHMS model with a weak Allee effect.** Fix the
female birth fraction $r$, the mating rate $\alpha$ and the harvesting rate $h$ (any real numbers),
and regard the stocking rate $s$ as a parameter of the system
$f' = r \alpha f^2 m (1 - f - m) - (1 + h) f$, $m' = (1 - r) \alpha f^2 m (1 - f - m) + (s - 1) m$.
Let $s \mapsto E(s) \in \mathbb{R}^2$ be equilibria of this system for all $s$ near $s_0$, with
$E$ continuous at $s_0$, and let $J(s)$ be the Jacobian matrix of the vector field at $E(s)$ for
the parameter $s$. Suppose that $\operatorname{tr} J(s_0) = 0$, $\det J(s_0) > 0$, and that
$s \mapsto \operatorname{tr} J(s)$ has a nonzero derivative at $s_0$. Then for every
$\varepsilon > 0$ there are a stocking rate $s$ with $|s - s_0| < \varepsilon$, a period $T > 0$
with $|T - 2\pi / \sqrt{\det J(s_0)}| < \varepsilon$, and a nonconstant $T$-periodic solution
$\gamma : \mathbb{R} \to \mathbb{R}^2$ of the system for the parameter $s$ that stays within
distance $\varepsilon$ of $E(s_0)$ (maximum distance) at all times.

Source: [E. Takyi, J. Bhattacharyya, R. D. Parshad and M. A. Beauregard, *Mimicking the TYC
strategy: Weak Allee effects, and a nonhyperbolic extinction boundary* (§3.1, Lemma 10; App.
B.3)][takyi2020mimicking], which states that under these three conditions at an interior
equilibrium the system exhibits periodic oscillations through a Hopf bifurcation as $s$ increases
through the critical value. The form of the conclusion is derived here. -/
theorem alleeField_hopf {r α h s₀ : ℝ} {E : ℝ → ℝ × ℝ}
    (hE : ∀ᶠ s in 𝓝 s₀, alleeField r α h s (E s) = 0) (hEc : ContinuousAt E s₀)
    (htr : (alleeJacobian r α h s₀ (E s₀)).trace = 0)
    (hdet : 0 < (alleeJacobian r α h s₀ (E s₀)).det) {c : ℝ} (hc : c ≠ 0)
    (htrans : HasDerivAt (fun s => (alleeJacobian r α h s (E s)).trace) c s₀) :
    ∀ ε > 0, ∃ s T : ℝ, ∃ γ : ℝ → ℝ × ℝ, |s - s₀| < ε ∧ 0 < T ∧
      |T - 2 * Real.pi / Real.sqrt (alleeJacobian r α h s₀ (E s₀)).det| < ε ∧
      (∀ t, HasDerivAt γ (alleeField r α h s (γ t)) t) ∧ (∀ t, γ (t + T) = γ t) ∧
      (∃ t, γ t ≠ γ 0) ∧ ∀ t, dist (γ t) (E s₀) < ε := by
  -- The planar system is embedded in `ℝ³` with a decoupled third equation `w' = -w`, and main's
  -- Hopf bifurcation theorem on `ℝ³` (`hopf_bifurcation_fin_three`) is applied to it.
  set F : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ := fun s x =>
    ![(alleeField r α h s (x 0, x 1)).1, (alleeField r α h s (x 0, x 1)).2, -x 2] with hFdef
  set J : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun s x =>
    !![alleeJacobian r α h s (x 0, x 1) 0 0, alleeJacobian r α h s (x 0, x 1) 0 1, 0;
      alleeJacobian r α h s (x 0, x 1) 1 0, alleeJacobian r α h s (x 0, x 1) 1 1, 0;
      0, 0, -1] with hJdef
  set e : ℝ → Fin 3 → ℝ := fun s => ![(E s).1, (E s).2, 0] with hedef
  have he01 : ∀ s, ((e s 0, e s 1) : ℝ × ℝ) = E s := fun s => by simp [hedef]
  have hJe : ∀ s, J s (e s) = !![alleeJacobian r α h s (E s) 0 0,
      alleeJacobian r α h s (E s) 0 1, 0; alleeJacobian r α h s (E s) 1 0,
      alleeJacobian r α h s (E s) 1 1, 0; 0, 0, -1] := fun s => by
    simp only [hJdef, he01]
  -- Regularity of the embedded system.
  have hF : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => F q.1 q.2) univ := by
    refine ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_)
    fin_cases i <;>
      simp only [hFdef, Fin.isValue, alleeField_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        cons_val_zero, cons_val_one, cons_val] <;> fun_prop
  have hJc : ∀ i j, ContDiffOn ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => J q.1 q.2 i j) univ := by
    intro i j
    refine ContDiff.contDiffOn ?_
    fin_cases i <;> fin_cases j <;>
      simp only [hJdef, Fin.isValue, alleeJacobian_def, of_apply, cons_val', cons_val_zero,
        cons_val_fin_one, cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val] <;>
      fun_prop
  have hJ : ∀ q ∈ (univ : Set (ℝ × (Fin 3 → ℝ))), HasFDerivAt (F q.1)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (J q.1 q.2))) q.2 := by
    rintro ⟨s, x⟩ -
    obtain ⟨L, hL, hLapp⟩ := hasFDerivAt_alleeField r α h s (x 0, x 1)
    set P : (Fin 3 → ℝ) →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1) with hP
    have hcomp : HasFDerivAt (fun y : Fin 3 → ℝ => alleeField r α h s (y 0, y 1)) (L.comp P) x :=
      hL.comp x P.hasFDerivAt
    refine hasFDerivAt_pi'.2 fun i => ?_
    fin_cases i
    · refine (hasFDerivAt_fst.comp x hcomp).congr_fderiv ?_
      ext y
      simp [hP, hLapp, hJdef, dotProduct, Fin.sum_univ_three]
    · refine (hasFDerivAt_snd.comp x hcomp).congr_fderiv ?_
      ext y
      simp [hP, hLapp, hJdef, dotProduct, Fin.sum_univ_three]
    · refine (hasFDerivAt_apply (𝕜 := ℝ) 2 x).neg.congr_fderiv ?_
      ext y
      simp [hJdef, dotProduct, Fin.sum_univ_three]
  -- The branch of equilibria.
  have he : ∀ᶠ k in 𝓝 s₀, F k (e k) = 0 := by
    filter_upwards [hE] with k hk
    ext i
    fin_cases i <;> simp [hFdef, hedef, hk]
  have hec : ContinuousAt e s₀ := by
    refine continuousAt_pi.2 fun i => ?_
    fin_cases i
    · exact hEc.fst
    · exact hEc.snd
    · exact continuousAt_const
  -- The coefficients of the characteristic polynomial along the branch: the Jacobian matrix of
  -- the embedded system has the characteristic polynomial `(λ² - τ λ + δ) (λ + 1)`, with
  -- `τ = tr J(s)` and `δ = det J(s)`, so its coefficients are `Ψ₁ = 1 - τ`, `Ψ₂ = δ - τ` and
  -- `Ψ₃ = δ`, and `Ψ₁ Ψ₂ - Ψ₃ = -τ (1 + δ - τ)` has the derivative `-τ'(s₀) (1 + δ(s₀))` at `s₀`.
  set τ : ℝ → ℝ := fun k => (alleeJacobian r α h k (E k)).trace with hτ
  set δ : ℝ → ℝ := fun k => (alleeJacobian r α h k (E k)).det with hδ
  have hcoeff : ∀ k, (J k (e k)).charpoly.coeff 2 = 1 - τ k ∧
      (J k (e k)).charpoly.coeff 1 = δ k - τ k ∧ (J k (e k)).charpoly.coeff 0 = δ k := by
    intro k
    rw [hJe]
    exact charpoly_coeff_block _
  have hδc : ContinuousAt δ s₀ := by
    have h1 : ContinuousAt (fun k => (E k).1) s₀ := hEc.fst
    have h2 : ContinuousAt (fun k => (E k).2) s₀ := hEc.snd
    simp only [hδ, Matrix.det_fin_two, alleeJacobian_def, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    fun_prop
  have hτc : ContinuousAt τ s₀ := htrans.continuousAt
  have htrans3 : HasDerivAt (fun k => (J k (e k)).charpoly.coeff 2 *
      (J k (e k)).charpoly.coeff 1 - (J k (e k)).charpoly.coeff 0)
      (c * (-(1 + δ s₀ - τ s₀))) s₀ := by
    have hfun : (fun k => (J k (e k)).charpoly.coeff 2 * (J k (e k)).charpoly.coeff 1 -
        (J k (e k)).charpoly.coeff 0) = fun k => τ k * (-(1 + δ k - τ k)) := by
      funext k
      rw [(hcoeff k).1, (hcoeff k).2.1, (hcoeff k).2.2]
      ring
    rw [hfun]
    exact hasDerivAt_mul_of_eq_zero htrans htr
      ((continuousAt_const.add hδc).sub hτc).neg
  have hτ0 : τ s₀ = 0 := htr
  have hδ0 : 0 < δ s₀ := hdet
  intro ε hε
  obtain ⟨k, T, γ, hk, hT, hTper, hγ, hγper, hγne, hγdist⟩ :=
    MathlibExt.Analysis.ODE.HopfBifurcationFinThree.hopf_bifurcation_fin_three isOpen_univ hF hJ
      hJc (mem_univ _) he hec
      (by rw [(hcoeff s₀).1, hτ0]; norm_num)
      (by rw [(hcoeff s₀).2.1, hτ0, sub_zero]; exact hδ0)
      (by rw [(hcoeff s₀).1, (hcoeff s₀).2.1, (hcoeff s₀).2.2, hτ0]; ring)
      (by rw [hτ0]; exact mul_ne_zero hc (by linarith)) htrans3 ε hε
  -- The third coordinate of the periodic solution vanishes, so its first two coordinates are a
  -- periodic solution of the planar system.
  have hγ2 : ∀ t, γ t 2 = 0 := by
    refine eq_zero_of_periodic hT (fun t => ?_) (fun t => congrFun (hγper t) 2)
    simpa [hFdef] using hasDerivAt_pi.1 (hγ t) 2
  refine ⟨k, T, fun t => (γ t 0, γ t 1), hk, hT, ?_, fun t => ?_, fun t => ?_, ?_, fun t => ?_⟩
  · rw [(hcoeff s₀).2.1, hτ0, sub_zero] at hTper
    exact hTper
  · refine ((hasDerivAt_pi.1 (hγ t) 0).prodMk (hasDerivAt_pi.1 (hγ t) 1)).congr_deriv ?_
    simp [hFdef]
  · simp [hγper t]
  · obtain ⟨t, ht⟩ := hγne
    refine ⟨t, fun h0 => ht (funext fun i => ?_)⟩
    fin_cases i
    · exact congrArg Prod.fst h0
    · exact congrArg Prod.snd h0
    · simp [hγ2]
  · have hd := hγdist t
    rw [Prod.dist_eq, max_lt_iff]
    rw [← he01 s₀]
    exact ⟨(dist_le_pi_dist (γ t) (e s₀) 0).trans_lt hd,
      (dist_le_pi_dist (γ t) (e s₀) 1).trans_lt hd⟩

end Domains.Biology.PopulationDynamics.FemaleHarvestingMaleStocking
