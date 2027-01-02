/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.ODE.LinearizedInstability
import PhyslibExt.EarthScience.ScalarEnergyBalanceAttraction

/-!
# Saddle-node bifurcation in smooth zero-dimensional energy-balance models

In the parameter-dependent zero-dimensional Budyko–Sellers model
`C * T' = F(T, Q) = Q * (1 - α T) - (A + B * T)` with a twice continuously differentiable albedo
`α` with values in `[0, 1)`, a critical point `(Tc, Qc)` with `Qc > 0` where the equilibrium and
marginal-stability conditions hold and `α'' Tc ≠ 0` is a nondegenerate fold.

## i. Overview

Near `(Tc, Qc)` the equilibria form the graph of the explicit `C²` function
`φ T = (A + B * T) / (1 - α T)`, with `φ Tc = Qc`, `φ' Tc = 0` and
`φ'' Tc = Qc * α'' Tc / (1 - α Tc)`. Since `φ''` keeps its sign near `Tc`, `φ` has a strict local
extremum there: for `Q` slightly beyond `Qc` on the side of the sign of `α'' Tc` there are exactly
two equilibria near `Tc`, and on the other side none. The equilibrium with `∂_T F < 0` is
asymptotically stable by `EarthScience.local_attraction_in_a_scalar_energy_balance_model`, and
the one with `∂_T F > 0` is unstable by Lyapunov's indirect method,
`MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt`, applied on
`Fin 1 → ℝ`.

The model is written out with the solar input `Q` as a parameter. The structure
`EarthScience.BudykoSellersModel` fixes the solar constant and asks for a continuous antitone
albedo, so it cannot express this parameter-dependent statement without extra hypotheses.

## ii. Key results

- `EarthScience.smooth_ebm_saddle_node_bifurcation`: the fold, its curvature, the local count and
  the stability of the two equilibria.

## iii. Table of contents

- A. A strict local minimum of a `C²` function
- B. Instability of a scalar equilibrium with positive slope
- C. The fold

## iv. References

- [M. Ghil, *Climate stability for a Sellers-type model*][ghil1976climate] (not read; unverified).

- [H. Kaper and H. Engler, *Mathematics and Climate* (Chapters 3–4)][kaper2013mathematics]
  (not read; unverified).

- [Y. A. Kuznetsov, *Elements of Applied Bifurcation Theory*
  (Section 3.2)][kuznetsov2004elements] (not read; unverified).
-/

public section

namespace EarthScience

/-! ## A. A strict local minimum of a `C²` function -/

/-- Near a critical point with positive second derivative, a `C²` function takes each value
slightly above its critical value exactly twice, once on each side with derivative of the
corresponding sign, and no value below it. -/
private lemma local_count {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) {c δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h1 : deriv ψ c = 0) (h2 : 0 < iteratedDeriv 2 ψ c) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ ε > 0,
      (∀ y, ψ c < y → y < ψ c + ε → ∃ T₁ T₂, T₁ ∈ Set.Ioo (c - δ) c ∧ T₂ ∈ Set.Ioo c (c + δ) ∧
        ψ T₁ = y ∧ ψ T₂ = y ∧ deriv ψ T₁ < 0 ∧ 0 < deriv ψ T₂ ∧
        ∀ T ∈ Set.Ioo (c - δ) (c + δ), ψ T = y → T = T₁ ∨ T = T₂) ∧
      (∀ y < ψ c, ∀ T ∈ Set.Ioo (c - δ) (c + δ), ψ T ≠ y) := by
  have hd2 : iteratedDeriv 2 ψ = deriv (deriv ψ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hc2 : Continuous (deriv (deriv ψ)) := hd2 ▸ hψ.continuous_iteratedDeriv 2 le_rfl
  have hc1 : Continuous (deriv ψ) := hψ.continuous_deriv (by norm_num)
  have hc0 : Continuous ψ := hψ.continuous
  rw [hd2] at h2
  obtain ⟨δ₁, hδ₁, hball⟩ :=
    Metric.eventually_nhds_iff.1 (hc2.continuousAt.eventually (lt_mem_nhds h2))
  set δ := min δ₁ δ₀ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₀
  have hpos2 : ∀ T ∈ Set.Ioo (c - δ) (c + δ), 0 < deriv (deriv ψ) T := by
    intro T hT
    apply hball
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hT.1, hT.2, min_le_left δ₁ δ₀]
  -- `ψ'` is strictly increasing near `c`
  have hmono1 : StrictMonoOn (deriv ψ) (Set.Ioo (c - δ) (c + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hc1.continuousOn
      (by rw [interior_Ioo]; exact hpos2)
  have hneg : ∀ T ∈ Set.Ioo (c - δ) c, deriv ψ T < 0 := fun T hT =>
    h1 ▸ hmono1 ⟨hT.1, by linarith [hT.2]⟩ ⟨by linarith, by linarith⟩ hT.2
  have hposd : ∀ T ∈ Set.Ioo c (c + δ), 0 < deriv ψ T := fun T hT =>
    h1 ▸ hmono1 ⟨by linarith, by linarith⟩ ⟨by linarith [hT.1], hT.2⟩ hT.1
  have hanti : StrictAntiOn ψ (Set.Ioc (c - δ) c) :=
    strictAntiOn_of_deriv_neg (convex_Ioc _ _) hc0.continuousOn
      (by rw [interior_Ioc]; exact hneg)
  have hmono : StrictMonoOn ψ (Set.Ico c (c + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Ico _ _) hc0.continuousOn
      (by rw [interior_Ico]; exact hposd)
  set a := c - δ / 2
  set b := c + δ / 2
  have ha : a ∈ Set.Ioc (c - δ) c := ⟨by simp only [a]; linarith, by simp only [a]; linarith⟩
  have hb : b ∈ Set.Ico c (c + δ) := ⟨by simp only [b]; linarith, by simp only [b]; linarith⟩
  have hca : ψ c < ψ a := hanti ha ⟨by linarith, le_rfl⟩ (by simp only [a]; linarith)
  have hcb : ψ c < ψ b := hmono ⟨le_rfl, by linarith⟩ hb (by simp only [b]; linarith)
  refine ⟨δ, hδ, min_le_right _ _, min (ψ a) (ψ b) - ψ c, by
    have := lt_min hca hcb; linarith, ?_, ?_⟩
  · intro y hy1 hy2
    have hya : y < ψ a := by linarith [min_le_left (ψ a) (ψ b)]
    have hyb : y < ψ b := by linarith [min_le_right (ψ a) (ψ b)]
    obtain ⟨T₁, hT₁, hψ₁⟩ := intermediate_value_Ioo' (by simp only [a]; linarith : a ≤ c)
      hc0.continuousOn ⟨hy1, hya⟩
    obtain ⟨T₂, hT₂, hψ₂⟩ := intermediate_value_Ioo (by simp only [b]; linarith : c ≤ b)
      hc0.continuousOn ⟨hy1, hyb⟩
    have hT₁' : T₁ ∈ Set.Ioo (c - δ) c := ⟨by linarith [hT₁.1, ha.1], hT₁.2⟩
    have hT₂' : T₂ ∈ Set.Ioo c (c + δ) := ⟨hT₂.1, by linarith [hT₂.2, hb.2]⟩
    refine ⟨T₁, T₂, hT₁', hT₂', hψ₁, hψ₂, hneg T₁ hT₁', hposd T₂ hT₂', ?_⟩
    intro T hT hψT
    rcases lt_trichotomy T c with hlt | heq | hgt
    · left
      exact hanti.injOn ⟨hT.1, hlt.le⟩ ⟨hT₁'.1, hT₁'.2.le⟩ (hψT.trans hψ₁.symm)
    · exact absurd (heq ▸ hψT) (ne_of_lt hy1)
    · right
      exact hmono.injOn ⟨hgt.le, hT.2⟩ ⟨hT₂'.1.le, hT₂'.2⟩ (hψT.trans hψ₂.symm)
  · intro y hy T hT hψT
    rcases le_or_gt T c with hle | hgt
    · have := hanti.antitoneOn ⟨hT.1, hle⟩ ⟨by linarith, le_rfl⟩ hle
      linarith
    · have := hmono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hgt.le, hT.2⟩ hgt.le
      linarith

/-! ## B. Instability of a scalar equilibrium with positive slope -/

/-- For `C > 0`, an equilibrium `Tu` of `C * T' = G(T)` with `G` continuously differentiable and
`G'(Tu) > 0` is unstable: some distance `η > 0` is reached from initial temperatures arbitrarily
close to `Tu`. This is Lyapunov's indirect method on `Fin 1 → ℝ`. -/
private lemma scalar_unstable {G : ℝ → ℝ} {C Tu d : ℝ} (hC : 0 < C) (hG : ContDiff ℝ 1 G)
    (hG0 : G Tu = 0) (hd : HasDerivAt G d Tu) (hdpos : 0 < d) :
    ∃ η > 0, ∀ δ > 0, ∃ T₀ : ℝ, |T₀ - Tu| < δ ∧ ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∃ T : ℝ → ℝ, T 0 = T₀ ∧
      (∀ t ∈ Set.Icc 0 t₁, HasDerivAt T (G (T t) / C) t) ∧ η ≤ |T t₁ - Tu| := by
  set f : (Fin 1 → ℝ) → Fin 1 → ℝ := fun v _ => G (v 0) / C with hfdef
  have hf0 : f (fun _ => Tu) = 0 := by
    funext i
    simp [hfdef, hG0]
  have hfC : ContDiff ℝ 1 f :=
    contDiff_pi.2 fun _ => (hG.comp (contDiff_pi.1 contDiff_id (0 : Fin 1))).div_const C
  have hfD : HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' !![d / C]))
      (fun _ => Tu) := by
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    have h0 : HasFDerivAt (fun v : Fin 1 → ℝ => v 0) (ContinuousLinearMap.proj 0)
        (fun _ : Fin 1 => Tu) :=
      hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 1 => ℝ) 0 _
    have h := (hd.div_const C).comp_hasFDerivAt (fun _ : Fin 1 => Tu) h0
    refine h.congr_fderiv ?_
    ext v
    simp [Matrix.toLin'_apply, dotProduct]
  have hspec : ((d / C : ℝ) : ℂ) ∈ spectrum ℂ ((!![d / C]).map (algebraMap ℝ ℂ)) := by
    have h1 : (!![d / C]).map (algebraMap ℝ ℂ) =
        algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) ((d / C : ℝ) : ℂ) := by
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.algebraMap_matrix_apply]
    rw [h1, spectrum.scalar_eq]
    rfl
  obtain ⟨η, hη, hmain⟩ :=
    MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt hf0 hfC hfD
      ⟨_, hspec, by simpa using div_pos hdpos hC⟩
  refine ⟨η, hη, fun δ hδ => ?_⟩
  obtain ⟨x₀, hx₀, t₁, ht₁, x, hx0, hx, hxT⟩ := hmain δ hδ
  refine ⟨x₀ 0, ?_, t₁, ht₁, fun t => x t 0, by simp [hx0], fun t ht => ?_, ?_⟩
  · have h := norm_le_pi_norm (x₀ - fun _ => Tu) 0
    simp only [Pi.sub_apply, Real.norm_eq_abs] at h
    linarith
  · simpa [hfdef] using hasDerivAt_pi.1 (hx t ht) 0
  · have h : ‖x t₁ - fun _ => Tu‖ ≤ |x t₁ 0 - Tu| := by
      refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
      fin_cases i
      simp [Real.norm_eq_abs]
    linarith

/-! ## C. The fold -/

/-- **Saddle-node bifurcation criterion for smooth 0D energy-balance models.** Let $C > 0$,
$A, B > 0$ and let $\alpha \in C^2(\mathbb{R}, [0, 1))$ be an albedo profile, and consider the
parameter-dependent zero-dimensional Budyko–Sellers model
$C\,\dot{T} = F(T, Q) := Q(1 - \alpha(T)) - (A + BT)$ for $Q > 0$. Suppose $(T_c, Q_c)$ with
$Q_c > 0$ satisfies the equilibrium and marginal-stability conditions

$$F(T_c, Q_c) = 0, \qquad \frac{\partial F}{\partial T}(T_c, Q_c) = -Q_c\,\alpha'(T_c) - B = 0,$$

together with the nondegeneracy condition $\alpha''(T_c) \neq 0$. Then there is a neighborhood
$U = (T_c - \delta, T_c + \delta)$ of $T_c$ on which, for $Q$ in $V = (0, \infty)$, the
equilibrium set $\{(T, Q) \in U \times V : F(T, Q) = 0\}$ is the graph of a unique $C^2$ function
$Q = \varphi(T)$, positive on $U$, with $\varphi(T_c) = Q_c$, $\varphi'(T_c) = 0$ and

$$\varphi''(T_c) = \frac{Q_c\,\alpha''(T_c)}{1 - \alpha(T_c)} \neq 0.$$

Consequently, for $Q$ near $Q_c$ on the side of $Q_c$ matching the sign of $\alpha''(T_c)$ there
are exactly two equilibria in $U$, one asymptotically stable ($\partial_T F < 0$) and one unstable
($\partial_T F > 0$), while on the opposite side of $Q_c$ there are no equilibria in $U$.
Asymptotic stability is the local exponential attraction of
`EarthScience.local_attraction_in_a_scalar_energy_balance_model` for $C\,\dot{T} = F(T, Q)$, and
instability is that of Lyapunov's indirect method: some distance $\eta > 0$ is reached from
initial temperatures arbitrarily close to the equilibrium. The positivity of $A$ and $B$ is part
of the model but is not used in the proof: the fold is local, and the equilibrium curve is
positive near $T_c$ because $Q_c > 0$ and $\alpha < 1$. The proof is derived here.

Source: as stated on the repository page `smooth-ebm-saddle-node-bifurcation.md` in
`graph/roadmap/EarthScience/atmosphere-and-climate/budyko-sellers-energy-balance/`, which credits
[M. Ghil, *Climate stability for a Sellers-type model*][ghil1976climate] (not read; unverified),
[H. Kaper and H. Engler, *Mathematics and Climate* (Chapters 3–4)][kaper2013mathematics]
(not read; unverified) and [Y. A. Kuznetsov, *Elements of Applied Bifurcation Theory*
(Section 3.2)][kuznetsov2004elements] (not read; unverified). -/
theorem smooth_ebm_saddle_node_bifurcation {C A B : ℝ} (hC : 0 < C) (_hA : 0 < A) (_hB : 0 < B)
    {α : ℝ → ℝ} (hα : ContDiff ℝ 2 α) (hα01 : ∀ T, α T ∈ Set.Ico 0 1) {Tc Qc : ℝ} (hQc : 0 < Qc)
    (heq : Qc * (1 - α Tc) - (A + B * Tc) = 0) (hmarg : -Qc * deriv α Tc - B = 0)
    (hnd : iteratedDeriv 2 α Tc ≠ 0) :
    ∃ δ > 0, ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧
      (∀ T ∈ Set.Ioo (Tc - δ) (Tc + δ), 0 < φ T ∧ ∀ Q ∈ Set.Ioi (0 : ℝ),
        (Q * (1 - α T) - (A + B * T) = 0 ↔ Q = φ T)) ∧
      (∀ ψ : ℝ → ℝ, (∀ T ∈ Set.Ioo (Tc - δ) (Tc + δ), ∀ Q ∈ Set.Ioi (0 : ℝ),
        (Q * (1 - α T) - (A + B * T) = 0 ↔ Q = ψ T)) →
          ∀ T ∈ Set.Ioo (Tc - δ) (Tc + δ), ψ T = φ T) ∧
      φ Tc = Qc ∧ deriv φ Tc = 0 ∧
      iteratedDeriv 2 φ Tc = Qc * iteratedDeriv 2 α Tc / (1 - α Tc) ∧
      iteratedDeriv 2 φ Tc ≠ 0 ∧
      ∃ ε > 0,
        (∀ Q, 0 < (Q - Qc) * iteratedDeriv 2 α Tc → |Q - Qc| < ε →
          ∃ Ts Tu, Ts ∈ Set.Ioo (Tc - δ) (Tc + δ) ∧ Tu ∈ Set.Ioo (Tc - δ) (Tc + δ) ∧ Ts ≠ Tu ∧
            Q * (1 - α Ts) - (A + B * Ts) = 0 ∧ Q * (1 - α Tu) - (A + B * Tu) = 0 ∧
            -Q * deriv α Ts - B < 0 ∧ 0 < -Q * deriv α Tu - B ∧
            (∀ T ∈ Set.Ioo (Tc - δ) (Tc + δ), Q * (1 - α T) - (A + B * T) = 0 →
              T = Ts ∨ T = Tu) ∧
            (∃ δ' K κ : ℝ, 0 < δ' ∧ 0 < K ∧ 0 < κ ∧ ∀ T₀ : ℝ, |T₀ - Ts| < δ' →
              ∃ T : ℝ → ℝ, T 0 = T₀ ∧
                IsIntegralCurveOn T (fun _ u => (Q * (1 - α u) - (A + B * u)) / C) (Set.Ici 0) ∧
                (∀ t ≥ 0, |T t - Ts| ≤ K * Real.exp (-(κ * t)) * |T₀ - Ts|) ∧
                ∀ S : ℝ → ℝ, S 0 = T₀ →
                  IsIntegralCurveOn S (fun _ u => (Q * (1 - α u) - (A + B * u)) / C)
                    (Set.Ici 0) → Set.EqOn S T (Set.Ici 0)) ∧
            ∃ η > 0, ∀ δ' > 0, ∃ T₀ : ℝ, |T₀ - Tu| < δ' ∧ ∃ t₁ : ℝ, 0 ≤ t₁ ∧
              ∃ T : ℝ → ℝ, T 0 = T₀ ∧
                (∀ t ∈ Set.Icc 0 t₁,
                  HasDerivAt T ((Q * (1 - α (T t)) - (A + B * T t)) / C) t) ∧
                η ≤ |T t₁ - Tu|) ∧
        (∀ Q, (Q - Qc) * iteratedDeriv 2 α Tc < 0 → |Q - Qc| < ε →
          ∀ T ∈ Set.Ioo (Tc - δ) (Tc + δ), Q * (1 - α T) - (A + B * T) ≠ 0) := by
  have hα1 : ∀ T, α T < 1 := fun T => (hα01 T).2
  have hden : ∀ T, 0 < 1 - α T := fun T => sub_pos.2 (hα1 T)
  set φ : ℝ → ℝ := fun T => (A + B * T) / (1 - α T) with hφdef
  have hφ : ContDiff ℝ 2 φ :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).div (contDiff_const.sub hα)
      fun T => (hden T).ne'
  have hgraph : ∀ T Q, Q * (1 - α T) - (A + B * T) = 0 ↔ Q = φ T := by
    intro T Q
    rw [sub_eq_zero, hφdef, eq_div_iff (hden T).ne']
  have hφc : φ Tc = Qc := ((hgraph Tc Qc).1 heq).symm
  have hid : ∀ T, φ T * (1 - α T) = A + B * T := fun T => by
    simp only [hφdef]; field_simp [(hden T).ne']
  -- first and second derivatives of `α` and `φ`
  have hα' : Differentiable ℝ (deriv α) := by
    simpa [iteratedDeriv_one] using hα.differentiable_iteratedDeriv 1 (by norm_num)
  have hφ' : Differentiable ℝ (deriv φ) := by
    simpa [iteratedDeriv_one] using hφ.differentiable_iteratedDeriv 1 (by norm_num)
  have dα : ∀ T, HasDerivAt α (deriv α T) T := fun T =>
    ((hα.differentiable (by norm_num)) T).hasDerivAt
  have dφ : ∀ T, HasDerivAt φ (deriv φ T) T := fun T =>
    ((hφ.differentiable (by norm_num)) T).hasDerivAt
  have dα' : ∀ T, HasDerivAt (deriv α) (deriv (deriv α) T) T := fun T => (hα' T).hasDerivAt
  have dφ' : ∀ T, HasDerivAt (deriv φ) (deriv (deriv φ) T) T := fun T => (hφ' T).hasDerivAt
  -- differentiating `φ * (1 - α) = A + B * T` once
  have hfirst : ∀ T, deriv φ T * (1 - α T) - φ T * deriv α T = B := by
    intro T
    have h1 : HasDerivAt (fun T => φ T * (1 - α T))
        (deriv φ T * (1 - α T) + φ T * (0 - deriv α T)) T :=
      (dφ T).mul ((hasDerivAt_const T 1).sub (dα T))
    have h2 : HasDerivAt (fun T => φ T * (1 - α T)) B T := by
      have : (fun T => φ T * (1 - α T)) = fun T => A + B * T := funext hid
      rw [this]
      simpa using ((hasDerivAt_id T).const_mul B).const_add A
    have := h1.unique h2
    linarith
  have hφ'c : deriv φ Tc = 0 := by
    have h := hfirst Tc
    rw [hφc] at h
    have h3 : deriv φ Tc * (1 - α Tc) = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_right (hden Tc).ne'
  -- differentiating once more
  have hd2 : ∀ f : ℝ → ℝ, iteratedDeriv 2 f = deriv (deriv f) := fun f => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hsecond : deriv (deriv φ) Tc * (1 - α Tc) - φ Tc * deriv (deriv α) Tc = 0 := by
    have h1 : HasDerivAt (fun T => deriv φ T * (1 - α T) - φ T * deriv α T)
        (deriv (deriv φ) Tc * (1 - α Tc) + deriv φ Tc * (0 - deriv α Tc) -
          (deriv φ Tc * deriv α Tc + φ Tc * deriv (deriv α) Tc)) Tc :=
      ((dφ' Tc).mul ((hasDerivAt_const Tc 1).sub (dα Tc))).sub ((dφ Tc).mul (dα' Tc))
    have h2 : HasDerivAt (fun T => deriv φ T * (1 - α T) - φ T * deriv α T) 0 Tc := by
      have : (fun T => deriv φ T * (1 - α T) - φ T * deriv α T) = fun _ => B := funext hfirst
      rw [this]
      exact hasDerivAt_const Tc B
    have := h1.unique h2
    rw [hφ'c] at this
    linarith
  have hφ''c : iteratedDeriv 2 φ Tc = Qc * iteratedDeriv 2 α Tc / (1 - α Tc) := by
    rw [hd2, hd2, eq_div_iff (hden Tc).ne']
    rw [hφc] at hsecond
    linarith
  have hφ''ne : iteratedDeriv 2 φ Tc ≠ 0 := by
    rw [hφ''c]
    exact div_ne_zero (mul_ne_zero hQc.ne' hnd) (hden Tc).ne'
  -- stability sign along the curve: `∂_T F (T, φ T) = -(1 - α T) * φ' T`
  have hstab : ∀ T, -φ T * deriv α T - B = -(1 - α T) * deriv φ T := fun T => by
    have := hfirst T
    linarith
  -- a neighbourhood where `φ > 0`
  obtain ⟨δ₀, hδ₀, hball⟩ :=
    Metric.eventually_nhds_iff.1 (hφ.continuous.continuousAt.eventually
      (lt_mem_nhds (hφc ▸ hQc : (0 : ℝ) < φ Tc)))
  have hposU : ∀ δ ≤ δ₀, ∀ T ∈ Set.Ioo (Tc - δ) (Tc + δ), 0 < φ T := by
    intro δ hδ T hT
    apply hball
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hT.1, hT.2]
  have hgraphU : ∀ δ ≤ δ₀, ∀ T ∈ Set.Ioo (Tc - δ) (Tc + δ), 0 < φ T ∧ ∀ Q ∈ Set.Ioi (0 : ℝ),
      (Q * (1 - α T) - (A + B * T) = 0 ↔ Q = φ T) :=
    fun δ hδ T hT => ⟨hposU δ hδ T hT, fun Q _ => hgraph T Q⟩
  have huniq : ∀ δ ≤ δ₀, ∀ ψ : ℝ → ℝ, (∀ T ∈ Set.Ioo (Tc - δ) (Tc + δ), ∀ Q ∈ Set.Ioi (0 : ℝ),
      (Q * (1 - α T) - (A + B * T) = 0 ↔ Q = ψ T)) →
        ∀ T ∈ Set.Ioo (Tc - δ) (Tc + δ), ψ T = φ T := by
    intro δ hδ ψ hψ T hT
    exact (((hψ T hT (φ T) (hposU δ hδ T hT)).1 ((hgraph T (φ T)).2 rfl))).symm
  -- the flux at fixed `Q`, its derivative, and the stability of its equilibria
  have hFC : ∀ Q, ContDiff ℝ 1 (fun u => Q * (1 - α u) - (A + B * u)) := fun Q =>
    (contDiff_const.mul (contDiff_const.sub (hα.of_le (by norm_num)))).sub
      (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hFd : ∀ Q T, HasDerivAt (fun u => Q * (1 - α u) - (A + B * u)) (-Q * deriv α T - B) T := by
    intro Q T
    have h := ((hasDerivAt_const T Q).mul ((hasDerivAt_const T (1 : ℝ)).sub (dα T))).sub
      ((hasDerivAt_const T A).add ((hasDerivAt_id T).const_mul B))
    convert h using 1 <;> first | (funext u; simp) | simp
  have hstable : ∀ Q T, Q * (1 - α T) - (A + B * T) = 0 → -Q * deriv α T - B < 0 →
      ∃ δ' K κ : ℝ, 0 < δ' ∧ 0 < K ∧ 0 < κ ∧ ∀ T₀ : ℝ, |T₀ - T| < δ' →
        ∃ S₀ : ℝ → ℝ, S₀ 0 = T₀ ∧
          IsIntegralCurveOn S₀ (fun _ u => (Q * (1 - α u) - (A + B * u)) / C) (Set.Ici 0) ∧
          (∀ t ≥ 0, |S₀ t - T| ≤ K * Real.exp (-(κ * t)) * |T₀ - T|) ∧
          ∀ S : ℝ → ℝ, S 0 = T₀ →
            IsIntegralCurveOn S (fun _ u => (Q * (1 - α u) - (A + B * u)) / C) (Set.Ici 0) →
              Set.EqOn S S₀ (Set.Ici 0) := fun Q T h0 hneg =>
    local_attraction_in_a_scalar_energy_balance_model hC (hFC Q).contDiffAt h0
      ((hFd Q T).deriv ▸ hneg)
  have hunstable : ∀ Q T, Q * (1 - α T) - (A + B * T) = 0 → 0 < -Q * deriv α T - B →
      ∃ η > 0, ∀ δ' > 0, ∃ T₀ : ℝ, |T₀ - T| < δ' ∧ ∃ t₁ : ℝ, 0 ≤ t₁ ∧
        ∃ S₀ : ℝ → ℝ, S₀ 0 = T₀ ∧
          (∀ t ∈ Set.Icc 0 t₁, HasDerivAt S₀ ((Q * (1 - α (S₀ t)) - (A + B * S₀ t)) / C) t) ∧
          η ≤ |S₀ t₁ - T| := fun Q T h0 hpos =>
    scalar_unstable hC (hFC Q) h0 (hFd Q T) hpos
  rcases lt_or_gt_of_ne hnd with hneg | hpos
  · -- concave fold: apply the local count to `-φ`
    have hψ : ContDiff ℝ 2 (fun T => -φ T) := hφ.neg
    have h1 : deriv (fun T => -φ T) Tc = 0 := by rw [deriv.fun_neg, hφ'c, neg_zero]
    have h2 : 0 < iteratedDeriv 2 (fun T => -φ T) Tc := by
      rw [show (fun T => -φ T) = -φ from rfl, iteratedDeriv_neg, hφ''c, neg_pos]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hQc hneg) (hden Tc)
    obtain ⟨δ, hδ, hδle, ε, hε, hcount, hnone⟩ := local_count hψ hδ₀ h1 h2
    refine ⟨δ, hδ, φ, hφ, hgraphU δ hδle, huniq δ hδle, hφc, hφ'c, hφ''c, hφ''ne,
      min ε Qc, lt_min hε hQc, ?_, ?_⟩
    · intro Q hside hclose
      have hQlt : Q < Qc := by
        by_contra h
        have h' := not_lt.1 h
        nlinarith
      have hy1 : -φ Tc < -Q := by rw [hφc]; linarith
      have hy2 : -Q < -φ Tc + ε := by
        rw [hφc]; linarith [abs_lt.1 (lt_of_lt_of_le hclose (min_le_left ε Qc))]
      obtain ⟨T₁, T₂, hT₁, hT₂, hψ₁, hψ₂, hd₁, hd₂, hall⟩ := hcount (-Q) hy1 hy2
      have hφ₁ : φ T₁ = Q := by linarith
      have hφ₂ : φ T₂ = Q := by linarith
      have hd₁' : 0 < deriv φ T₁ := by
        rw [deriv.fun_neg] at hd₁; linarith
      have hd₂' : deriv φ T₂ < 0 := by
        rw [deriv.fun_neg] at hd₂; linarith
      have hs : -Q * deriv α T₁ - B < 0 := by
        rw [← hφ₁, hstab]
        nlinarith [hden T₁]
      have hu : 0 < -Q * deriv α T₂ - B := by
        rw [← hφ₂, hstab]
        nlinarith [hden T₂]
      have hF₁ := (hgraph T₁ Q).2 hφ₁.symm
      have hF₂ := (hgraph T₂ Q).2 hφ₂.symm
      refine ⟨T₁, T₂, ⟨hT₁.1, by linarith [hT₁.2]⟩, ⟨by linarith [hT₂.1], hT₂.2⟩,
        ne_of_lt (hT₁.2.trans hT₂.1), hF₁, hF₂, hs, hu, ?_, hstable Q T₁ hF₁ hs,
        hunstable Q T₂ hF₂ hu⟩
      intro T hT hFT
      exact hall T hT (by rw [← (hgraph T Q).1 hFT])
    · intro Q hside hclose T hT hFT
      have hQgt : Qc < Q := by
        by_contra h
        have h' := not_lt.1 h
        nlinarith
      exact hnone (-Q) (by rw [hφc]; linarith) T hT (by rw [← (hgraph T Q).1 hFT])
  · -- convex fold: apply the local count to `φ`
    have h2 : 0 < iteratedDeriv 2 φ Tc := by
      rw [hφ''c]
      exact div_pos (mul_pos hQc hpos) (hden Tc)
    obtain ⟨δ, hδ, hδle, ε, hε, hcount, hnone⟩ := local_count hφ hδ₀ hφ'c h2
    refine ⟨δ, hδ, φ, hφ, hgraphU δ hδle, huniq δ hδle, hφc, hφ'c, hφ''c, hφ''ne,
      min ε Qc, lt_min hε hQc, ?_, ?_⟩
    · intro Q hside hclose
      have hQgt : Qc < Q := by
        by_contra h
        have h' := not_lt.1 h
        nlinarith
      have hy1 : φ Tc < Q := by rw [hφc]; exact hQgt
      have hy2 : Q < φ Tc + ε := by
        rw [hφc]; linarith [abs_lt.1 (lt_of_lt_of_le hclose (min_le_left ε Qc))]
      obtain ⟨T₁, T₂, hT₁, hT₂, hφ₁, hφ₂, hd₁, hd₂, hall⟩ := hcount Q hy1 hy2
      have hs : -Q * deriv α T₂ - B < 0 := by
        rw [← hφ₂, hstab]
        nlinarith [hden T₂]
      have hu : 0 < -Q * deriv α T₁ - B := by
        rw [← hφ₁, hstab]
        nlinarith [hden T₁]
      have hF₁ := (hgraph T₁ Q).2 hφ₁.symm
      have hF₂ := (hgraph T₂ Q).2 hφ₂.symm
      refine ⟨T₂, T₁, ⟨by linarith [hT₂.1], hT₂.2⟩, ⟨hT₁.1, by linarith [hT₁.2]⟩,
        ne_of_gt (hT₁.2.trans hT₂.1), hF₂, hF₁, hs, hu, ?_, hstable Q T₂ hF₂ hs,
        hunstable Q T₁ hF₁ hu⟩
      intro T hT hFT
      rcases hall T hT ((hgraph T Q).1 hFT).symm with h | h
      · exact Or.inr h
      · exact Or.inl h
    · intro Q hside hclose T hT hFT
      have hQlt : Q < Qc := by
        by_contra h
        have h' := not_lt.1 h
        nlinarith
      exact hnone Q (by rw [hφc]; exact hQlt) T hT ((hgraph T Q).1 hFT).symm

end EarthScience
