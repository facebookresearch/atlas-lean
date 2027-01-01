/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.LocalExponentialStability
import MathlibExt.Analysis.ODE.LinearizedInstability
import MathlibExt.Analysis.ODE.ScalarStability
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.LinearCombination

/-!
# Bistability from autophosphorylation at a single site

A protein has an unphosphorylated form X (concentration $x$) and a phosphorylated form Y
(concentration $y$). X phosphorylates itself in trans ($2X \to X + Y$, rate $k_1$), Y
phosphorylates X ($X + Y \to 2Y$, rate $k_8$), an external kinase E (concentration $e$)
phosphorylates X through a complex XE (concentration $d$; binding and unbinding rates $k_5, k_6$,
catalysis rate $k_7$), and a phosphatase F (concentration $f$) dephosphorylates Y through a complex
YF (concentration $c$; binding and unbinding rates $k_2, k_3$, catalysis rate $k_4$), all rates
positive. The totals $A = x + y + c + d$, $B = c + f$ and $C = d + e$ are conserved.

Without the external kinase ($C = 0$) and after the Michaelis–Menten reduction for the phosphatase,
with $K_{M1} = (k_3 + k_4)/k_2$, the phosphorylated form obeys the scalar equation

$$y' = k_1 (A - y)^2 + k_8 (A - y) y - \frac{B k_4 y}{K_{M1} + y}.$$

For $A = k_1 = k_4 = 1$, $k_8 = 13$, $B = 5$ and $K_{M1} = 1/6$, which satisfy $k_8 / k_1 > 2$ and
$A^2 k_1 < B k_4$, this equation has exactly three steady states with $y \ge 0$, all hyperbolic:
two locally exponentially stable ones and an unstable one between them. With an external kinase
but without the reaction $X + Y \to 2Y$ ($k_8 = 0$), the full mass-action system has at most one
steady state with all concentrations positive for given totals $A$, $B$ and $C$.

## Main results

* `reduced_bistable`: three hyperbolic steady states of the reduced equation, two locally
  exponentially stable and one unstable.
* `externalKinase_steadyState_unique`: uniqueness of positive steady states with an external
  kinase and $k_8 = 0$.

## References

* [Lisa Maria Kreusser and Alan D. Rendall, *Autophosphorylation and the dynamics of the
  activation of Lck* (Section 2, Section 3 (Theorems 1–3), Section 4 (Lemma 2,
  Theorem 4))][kreusser2021autophosphorylation] (not read; unverified)
-/

public section

namespace Domains.Biology.SystemsBiology.LckAutophosphorylation

open Set Filter Topology Matrix MathlibExt.Analysis.ODE

/-- The derivative of the reduced field $k_1 (A - y)^2 + k_8 (A - y) y - B k_4 y/(K_{M1} + y)$ at
$A = k_1 = k_4 = 1$, $k_8 = 13$, $B = 5$, $K_{M1} = 1/6$, away from the pole $y = -1/6$. -/
private theorem hasDerivAt_reduced (y : ℝ) (hy : 1 / 6 + y ≠ 0) :
    HasDerivAt (fun y : ℝ => 1 * (1 - y) ^ 2 + 13 * (1 - y) * y - 5 * 1 * y / (1 / 6 + y))
      (-2 * (1 - y) + 13 * (1 - 2 * y) - 5 * (1 / 6) / (1 / 6 + y) ^ 2) y := by
  have h1 : HasDerivAt (fun y : ℝ => 1 * (1 - y) ^ 2) (1 * (2 * (1 - y) ^ 1 * (0 - 1))) y :=
    (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).pow 2).const_mul 1
  have h2 : HasDerivAt (fun y : ℝ => 13 * (1 - y) * y)
      (13 * (0 - 1) * y + 13 * (1 - y) * 1) y :=
    (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).const_mul 13).mul (hasDerivAt_id y)
  have h3 : HasDerivAt (fun y : ℝ => 5 * 1 * y / (1 / 6 + y))
      (((5 * 1) * 1 * (1 / 6 + y) - 5 * 1 * y * (0 + 1)) / (1 / 6 + y) ^ 2) y :=
    ((hasDerivAt_id y).const_mul (5 * 1)).div ((hasDerivAt_const y (1 / 6 : ℝ)).add
      (hasDerivAt_id y)) hy
  convert (h1.add h2).sub h3 using 1
  field_simp
  ring

/-- A zero of a continuously differentiable scalar field with positive derivative is unstable:
solutions starting arbitrarily close to it reach a fixed distance from it. The one-dimensional
case of the linearization theorem. -/
private theorem exists_escape_of_hasDerivAt {g : ℝ → ℝ} {r c : ℝ} (hg : ContDiff ℝ 1 g)
    (hgr : g r = 0) (hd : HasDerivAt g c r) (hc : 0 < c) :
    ∃ ε > 0, ∀ η > 0, ∃ y₀ : ℝ, |y₀ - r| < η ∧ ∃ T : ℝ, 0 ≤ T ∧ ∃ y : ℝ → ℝ, y 0 = y₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivAt y (g (y t)) t) ∧ ε ≤ |y T - r| := by
  set F : (Fin 1 → ℝ) → Fin 1 → ℝ := fun v _ => g (v 0) with hF
  have hFz : F (fun _ : Fin 1 => r) = 0 := by
    funext i
    simp [hF, hgr]
  have hFC : ContDiff ℝ 1 F :=
    contDiff_pi.2 fun _ => hg.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1))
  have hFd : HasFDerivAt F (LinearMap.toContinuousLinearMap
      (Matrix.toLin' (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) (fun _ : Fin 1 => r) := by
    rw [hasFDerivAt_pi']
    intro i
    have h0 : HasFDerivAt (fun v : Fin 1 → ℝ => v 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) (fun _ : Fin 1 => r) :=
      hasFDerivAt_apply 0 _
    have h1 : HasFDerivAt g (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c)
        ((fun v : Fin 1 → ℝ => v 0) (fun _ : Fin 1 => r)) := hd.hasFDerivAt
    refine (h1.comp (fun _ : Fin 1 => r) h0).congr_fderiv ?_
    ext v
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [mul_comm]
  have hspec : ∃ μ ∈ spectrum ℂ ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map (algebraMap ℝ ℂ)),
      0 < μ.re := ⟨c, by rw [Matrix.spectrum_smul_one]; rfl, by simpa using hc⟩
  obtain ⟨ε, hε, hesc⟩ :=
    LinearizedInstability.exists_unstable_of_hasFDerivAt hFz hFC hFd hspec
  have hcoord : ∀ v : Fin 1 → ℝ, ‖v - fun _ : Fin 1 => r‖ = |v 0 - r| := fun v => by
    rw [show (v - fun _ : Fin 1 => r) = fun _ : Fin 1 => v 0 - r from
      funext fun i => by rw [Subsingleton.elim i 0]; rfl, pi_norm_const, Real.norm_eq_abs]
  refine ⟨ε, hε, fun η hη => ?_⟩
  obtain ⟨x₀, hx₀, T, hT, x, hx0, hx, hxT⟩ := hesc η hη
  refine ⟨x₀ 0, by rw [← hcoord]; exact hx₀, T, hT, fun t => x t 0, by simp [hx0],
    fun t ht => ?_, by rw [← hcoord]; exact hxT⟩
  simpa [hF] using hasDerivAt_pi.1 (hx t ht) 0

/-- An escape from a point for a scalar field gives an escape for every field that agrees with it
within a fixed distance of the point: stop each escaping solution when it first reaches a smaller
distance. -/
private theorem exists_escape_of_eqOn {g h : ℝ → ℝ} {r ρ : ℝ} (hρ : 0 < ρ)
    (hgh : ∀ y, |y - r| ≤ ρ → g y = h y)
    (hesc : ∃ ε > 0, ∀ η > 0, ∃ y₀ : ℝ, |y₀ - r| < η ∧ ∃ T : ℝ, 0 ≤ T ∧ ∃ y : ℝ → ℝ,
      y 0 = y₀ ∧ (∀ t ∈ Icc 0 T, HasDerivAt y (g (y t)) t) ∧ ε ≤ |y T - r|) :
    ∃ ε > 0, ∀ η > 0, ∃ y₀ : ℝ, |y₀ - r| < η ∧ ∃ T : ℝ, 0 ≤ T ∧ ∃ y : ℝ → ℝ,
      y 0 = y₀ ∧ (∀ t ∈ Icc 0 T, HasDerivAt y (h (y t)) t) ∧ ε ≤ |y T - r| := by
  obtain ⟨ε, hε, hesc⟩ := hesc
  refine ⟨min ε ρ, lt_min hε hρ, fun η hη => ?_⟩
  set ε' := min ε ρ with hε'
  obtain ⟨y₀, hy₀, T, hT, y, hy0, hy, hyT⟩ := hesc (min η ε') (lt_min hη (lt_min hε hρ))
  have hcont : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun t => |y t - r|) (Icc 0 T) := (hcont.sub continuousOn_const).abs
  set S := Icc 0 T ∩ (fun t => |y t - r|) ⁻¹' Ici ε' with hS
  have hSc : IsClosed S := hd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hTS : T ∈ S := ⟨⟨hT, le_rfl⟩, (min_le_left ε ρ).trans hyT⟩
  set T' := sInf S with hT'
  have hT'S : T' ∈ S := hSc.csInf_mem ⟨T, hTS⟩ hbdd
  have hT'le : T' ≤ T := csInf_le hbdd hTS
  have hbelow : ∀ t ∈ Ico 0 T', |y t - r| < ε' := fun t ht => by
    by_contra hge
    have hmem : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hT'le⟩, not_lt.1 hge⟩
    exact absurd (csInf_le hbdd hmem) (not_le.2 ht.2)
  have hT'pos : 0 < T' := by
    rcases hT'S.1.1.lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have h1 := hT'S.2
      simp only [mem_preimage, mem_Ici] at h1
      rw [← h0, hy0] at h1
      linarith [hy₀, min_le_right η ε']
  have hle : ∀ t ∈ Icc 0 T', |y t - r| ≤ ε' := by
    have hC : IsClosed (Icc 0 T ∩ (fun t => |y t - r|) ⁻¹' Iic ε') :=
      hd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : Ico 0 T' ⊆ Icc 0 T ∩ (fun t => |y t - r|) ⁻¹' Iic ε' := fun t ht =>
      ⟨⟨ht.1, ht.2.le.trans hT'le⟩, (hbelow t ht).le⟩
    have hcl := closure_minimal hsub hC
    rw [closure_Ico hT'pos.ne] at hcl
    exact fun t ht => (hcl ht).2
  refine ⟨y₀, hy₀.trans_le (min_le_left _ _), T', hT'pos.le, y, hy0, fun t ht => ?_, hT'S.2⟩
  have hder := hy t ⟨ht.1, ht.2.trans hT'le⟩
  rwa [hgh (y t) ((hle t ht).trans (min_le_right _ _))] at hder

/-- **Bistability of the reduced autophosphorylation equation.** A protein has an
unphosphorylated form X and a phosphorylated form Y of total concentration $A$; X phosphorylates
itself in trans ($2X \to X + Y$, rate $k_1$), Y phosphorylates X ($X + Y \to 2Y$, rate $k_8$), there
is no external kinase, and a phosphatase of total concentration $B$, with catalysis rate $k_4$ and
Michaelis constant $K_{M1}$, dephosphorylates Y. After the Michaelis–Menten reduction for the
phosphatase, the concentration $y$ of Y obeys $y' = f(y)$ with

$$f(y) = k_1 (A - y)^2 + k_8 (A - y) y - \frac{B k_4 y}{K_{M1} + y}.$$

For $A = k_1 = k_4 = 1$, $k_8 = 13$, $B = 5$ and $K_{M1} = 1/6$, so that
$\alpha = k_8 / k_1 > 2$ and $A^2 k_1 < B k_4$:

1. the steady states with $y \ge 0$ are exactly $y = 1/6$, $y = 1/4$ and $y = 1/3$;
2. $f$ has derivative $-1/2$, $1/5$ and $-1/3$ at them, so all three are hyperbolic;
3. $y = 1/6$ and $y = 1/3$ are locally exponentially stable;
4. $y = 1/4$ is unstable: there is $\varepsilon > 0$ such that, for every $\eta > 0$, some solution
   starting within $\eta$ of $1/4$ reaches distance at least $\varepsilon$ from it.

Exhibiting these particular parameter values, rather than all large enough $k_8$ and all small
enough $K_{M1}$, is introduced here.

Source: Derived here from the repository page
[Bistability from autophosphorylation at a single site](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/autophosphorylation-dynamics-of-lck/bistability-from-autophosphorylation-at-a-single-site.md),
which credits [Lisa Maria Kreusser and Alan D. Rendall, *Autophosphorylation and the dynamics of
the activation of Lck* (Section 2, Section 3 (Theorems 1–3), Section 4 (Lemma 2,
Theorem 4))][kreusser2021autophosphorylation] (not read; unverified). -/
theorem reduced_bistable :
    let f : ℝ → ℝ := fun y => 1 * (1 - y) ^ 2 + 13 * (1 - y) * y - 5 * 1 * y / (1 / 6 + y)
    (2 < (13 : ℝ) / 1 ∧ (1 : ℝ) ^ 2 * 1 < 5 * 1) ∧
      (∀ y : ℝ, 0 ≤ y → (f y = 0 ↔ y = 1 / 6 ∨ y = 1 / 4 ∨ y = 1 / 3)) ∧
      (HasDerivAt f (-1 / 2) (1 / 6) ∧ HasDerivAt f (1 / 5) (1 / 4) ∧
        HasDerivAt f (-1 / 3) (1 / 3)) ∧
      (IsLocallyExponentiallyStable f (1 / 6) ∧ IsLocallyExponentiallyStable f (1 / 3)) ∧
      ∃ ε > 0, ∀ η > 0, ∃ y₀ : ℝ, |y₀ - 1 / 4| < η ∧ ∃ T : ℝ, 0 ≤ T ∧ ∃ y : ℝ → ℝ,
        y 0 = y₀ ∧ (∀ t ∈ Icc 0 T, HasDerivAt y (f (y t)) t) ∧ ε ≤ |y T - 1 / 4| := by
  intro f
  have hfac : ∀ y : ℝ, 0 < 1 / 6 + y →
      f y = -12 * (y - 1 / 6) * (y - 1 / 4) * (y - 1 / 3) / (1 / 6 + y) := fun y hy => by
    have h6 : 1 + y * 6 ≠ 0 := by linarith
    have h6' : 1 / 6 + y ≠ 0 := hy.ne'
    simp only [f]
    field_simp
    ring
  have hd6 : HasDerivAt f (-1 / 2) (1 / 6) := by
    convert hasDerivAt_reduced (1 / 6) (by norm_num) using 1
    norm_num
  have hd4 : HasDerivAt f (1 / 5) (1 / 4) := by
    convert hasDerivAt_reduced (1 / 4) (by norm_num) using 1
    norm_num
  have hd3 : HasDerivAt f (-1 / 3) (1 / 3) := by
    convert hasDerivAt_reduced (1 / 3) (by norm_num) using 1
    norm_num
  have hz : ∀ y : ℝ, y = 1 / 6 ∨ y = 1 / 4 ∨ y = 1 / 3 → f y = 0 := by
    rintro y (rfl | rfl | rfl) <;> simp only [f] <;> norm_num
  refine ⟨by norm_num, fun y hy0 => ⟨fun hy => ?_, hz y⟩, ⟨hd6, hd4, hd3⟩,
    ⟨ScalarStability.scalar_sign_decay_of_hasDerivAt (hz _ (Or.inl rfl)) hd6 (by norm_num),
      ScalarStability.scalar_sign_decay_of_hasDerivAt (hz _ (Or.inr (Or.inr rfl))) hd3
        (by norm_num)⟩, ?_⟩
  · -- the steady states are the roots of the cubic numerator
    have hpos : 0 < 1 / 6 + y := by linarith
    rw [hfac y hpos, div_eq_zero_iff, or_iff_left hpos.ne'] at hy
    rcases mul_eq_zero.1 hy with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · rcases mul_eq_zero.1 h2 with h3 | h3
        · norm_num at h3
        · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · -- instability of `1/4`, through a continuously differentiable field equal to `f` near it
    set φ : ℝ → ℝ := fun y => Real.smoothTransition (24 * y + 3) with hφ
    set g : ℝ → ℝ := fun y => 1 * (1 - y) ^ 2 + 13 * (1 - y) * y -
      5 * 1 * y * φ y / (1 / 6 + y) with hg
    have hφ1 : ∀ y, -1 / 12 ≤ y → φ y = 1 := fun y hy =>
      Real.smoothTransition.one_of_one_le (by linarith)
    have hφ0 : ∀ y, y ≤ -1 / 8 → φ y = 0 := fun y hy =>
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have hgf : ∀ y, -1 / 12 ≤ y → g y = f y := fun y hy => by
      simp only [hg, f, hφ1 y hy, mul_one]
    have hφC : ContDiff ℝ 1 φ :=
      (Real.smoothTransition.contDiff (n := 1)).comp ((contDiff_const.mul contDiff_id).add
        contDiff_const)
    have hgC : ContDiff ℝ 1 g := by
      rw [contDiff_iff_contDiffAt]
      intro y
      have hp : ContDiffAt ℝ 1 (fun y : ℝ => 1 * (1 - y) ^ 2 + 13 * (1 - y) * y) y := by
        fun_prop
      refine hp.sub ?_
      rcases lt_or_ge y (-1 / 8) with hy | hy
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hy] with z hz
        simp [hφ0 z (le_of_lt hz)]
      · exact ((contDiffAt_const.mul contDiffAt_id).mul hφC.contDiffAt).div
          (contDiffAt_const.add contDiffAt_id) (by linarith)
    have hgd : HasDerivAt g (1 / 5) (1 / 4) := by
      refine hd4.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show (-1 / 12 : ℝ) < 1 / 4 by norm_num)] with z hz
      exact hgf z hz.out.le
    have hg4 : g (1 / 4) = 0 := by
      rw [hgf _ (by norm_num)]
      exact hz _ (Or.inr (Or.inl rfl))
    refine exists_escape_of_eqOn (g := g) (by norm_num : (0 : ℝ) < 1 / 4) (fun y hy => hgf y ?_)
      (exists_escape_of_hasDerivAt hgC hg4 hgd (by norm_num))
    have := (abs_le.1 hy).1
    linarith

/-- **Uniqueness of positive steady states with an external kinase.** A protein has an
unphosphorylated form X (concentration $x$) and a phosphorylated form Y (concentration $y$); X
phosphorylates itself in trans ($2X \to X + Y$, rate $k_1$), an external kinase E (concentration
$e$) binds X into a complex XE (concentration $d$) with rates $k_5$ (binding) and $k_6$ (unbinding)
and turns it into Y + E with rate $k_7$, and a phosphatase F (concentration $f$) binds Y into a
complex YF (concentration $c$) with rates $k_2$ and $k_3$ and turns it into X + F with rate $k_4$;
all rates are positive and there is no reaction $X + Y \to 2Y$. The mass-action system is

$$\begin{aligned}
\dot x &= -k_1 x^2 + k_4 c - k_5 e x + k_6 d, & \dot d &= k_5 e x - (k_6 + k_7) d, &
\dot e &= -k_5 e x + (k_6 + k_7) d, \\
\dot c &= k_2 f y - (k_3 + k_4) c, & \dot f &= -k_2 f y + (k_3 + k_4) c, &
\dot y &= k_1 x^2 - k_2 f y + k_3 c + k_7 d.
\end{aligned}$$

If two steady states $(x, y, c, d, e, f)$ and $(x', y', c', d', e', f')$ have all concentrations
positive and the same totals $A = x + y + c + d$, $B = c + f$ and $C = d + e$, then they are equal:
for given totals there is at most one steady state with all concentrations positive. The page
states that, without the reaction $X + Y \to 2Y$, some parameters give three positive steady
states; this theorem shows that, for given totals, there is at most one.

Source: Derived here from the repository page
[Bistability from autophosphorylation at a single site](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/autophosphorylation-dynamics-of-lck/bistability-from-autophosphorylation-at-a-single-site.md),
which credits [Lisa Maria Kreusser and Alan D. Rendall, *Autophosphorylation and the dynamics of
the activation of Lck* (Section 2, Section 3 (Theorems 1–3), Section 4 (Lemma 2,
Theorem 4))][kreusser2021autophosphorylation] (not read; unverified). -/
theorem externalKinase_steadyState_unique {k₁ k₂ k₃ k₄ k₅ k₆ k₇ : ℝ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) (hk₅ : 0 < k₅) (hk₆ : 0 < k₆) (hk₇ : 0 < k₇)
    {x y c d e f x' y' c' d' e' f' : ℝ}
    (hpos : 0 < x ∧ 0 < y ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f)
    (hpos' : 0 < x' ∧ 0 < y' ∧ 0 < c' ∧ 0 < d' ∧ 0 < e' ∧ 0 < f')
    (hss : -k₁ * x ^ 2 + k₄ * c - k₅ * e * x + k₆ * d = 0 ∧ k₅ * e * x - (k₆ + k₇) * d = 0 ∧
      -k₅ * e * x + (k₆ + k₇) * d = 0 ∧ k₂ * f * y - (k₃ + k₄) * c = 0 ∧
      -k₂ * f * y + (k₃ + k₄) * c = 0 ∧ k₁ * x ^ 2 - k₂ * f * y + k₃ * c + k₇ * d = 0)
    (hss' : -k₁ * x' ^ 2 + k₄ * c' - k₅ * e' * x' + k₆ * d' = 0 ∧
      k₅ * e' * x' - (k₆ + k₇) * d' = 0 ∧ -k₅ * e' * x' + (k₆ + k₇) * d' = 0 ∧
      k₂ * f' * y' - (k₃ + k₄) * c' = 0 ∧ -k₂ * f' * y' + (k₃ + k₄) * c' = 0 ∧
      k₁ * x' ^ 2 - k₂ * f' * y' + k₃ * c' + k₇ * d' = 0)
    (hA : x + y + c + d = x' + y' + c' + d') (hB : c + f = c' + f') (hC : d + e = d' + e') :
    x = x' ∧ y = y' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' := by
  -- Along steady states with the same totals `B` and `C`, the total `A` increases strictly with
  -- the unphosphorylated form.
  have key : ∀ x y c d e f x' y' c' d' e' f' : ℝ,
      (0 < x ∧ 0 < y ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f) →
      (0 < x' ∧ 0 < y' ∧ 0 < c' ∧ 0 < d' ∧ 0 < e' ∧ 0 < f') →
      -k₁ * x ^ 2 + k₄ * c - k₅ * e * x + k₆ * d = 0 → k₅ * e * x - (k₆ + k₇) * d = 0 →
      k₂ * f * y - (k₃ + k₄) * c = 0 →
      -k₁ * x' ^ 2 + k₄ * c' - k₅ * e' * x' + k₆ * d' = 0 →
      k₅ * e' * x' - (k₆ + k₇) * d' = 0 → k₂ * f' * y' - (k₃ + k₄) * c' = 0 →
      c + f = c' + f' → d + e = d' + e' → x < x' → x + y + c + d < x' + y' + c' + d' := by
    intro x y c d e f x' y' c' d' e' f' hp hp' h1 h2 h4 h1' h2' h4' hB hC hx
    obtain ⟨hx0, hy0, hc0, hd0, he0, hf0⟩ := hp
    obtain ⟨hx0', hy0', hc0', hd0', he0', hf0'⟩ := hp'
    -- the kinase complex increases
    have hd : d < d' := by
      have hK : 0 < k₆ + k₇ + k₅ * x' := by positivity
      have h : (d' - d) * (k₆ + k₇ + k₅ * x') = k₅ * (x' - x) * e := by
        linear_combination -h2' + h2 - k₅ * x' * hC
      have hr : 0 < k₅ * (x' - x) * e := by
        have : 0 < x' - x := by linarith
        positivity
      by_contra hle
      have : (d' - d) * (k₆ + k₇ + k₅ * x') ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hK.le
      linarith
    -- the phosphatase complex increases
    have hc : c < c' := by
      have hk4c : k₄ * c = k₁ * x ^ 2 + k₇ * d := by linarith
      have hk4c' : k₄ * c' = k₁ * x' ^ 2 + k₇ * d' := by linarith
      have : k₄ * c < k₄ * c' := by
        rw [hk4c, hk4c']
        have hsq : x ^ 2 < x' ^ 2 := pow_lt_pow_left₀ hx hx0.le (by norm_num)
        exact add_lt_add (mul_lt_mul_of_pos_left hsq hk₁) (mul_lt_mul_of_pos_left hd hk₇)
      exact lt_of_mul_lt_mul_left this hk₄.le
    -- the phosphorylated form increases
    have hy : y < y' := by
      have hf : f' < f := by linarith
      have h3 : k₂ * f' * y' = (k₃ + k₄) * c' := by linarith
      have h3' : k₂ * f * y = (k₃ + k₄) * c := by linarith
      have hlt : k₂ * f' * y < k₂ * f' * y' := by
        have : (k₃ + k₄) * c < (k₃ + k₄) * c' := mul_lt_mul_of_pos_left hc (by positivity)
        have : k₂ * f' * y < k₂ * f * y :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hf hk₂) hy0
        linarith
      exact lt_of_mul_lt_mul_left hlt (by positivity)
    linarith
  obtain ⟨h1, h2, -, h4, -, -⟩ := hss
  obtain ⟨h1', h2', -, h4', -, -⟩ := hss'
  have hx : x = x' := by
    rcases lt_trichotomy x x' with hlt | heq | hgt
    · have := key x y c d e f x' y' c' d' e' f' hpos hpos' h1 h2 h4 h1' h2' h4' hB hC hlt
      linarith
    · exact heq
    · have := key x' y' c' d' e' f' x y c d e f hpos' hpos h1' h2' h4' h1 h2 h4 hB.symm hC.symm
        hgt
      linarith
  subst hx
  have hd : d = d' := by
    have hK : 0 < k₆ + k₇ + k₅ * x := by
      have := hpos.1
      positivity
    have h : (d' - d) * (k₆ + k₇ + k₅ * x) = 0 := by
      linear_combination -h2' + h2 - k₅ * x * hC
    rcases mul_eq_zero.1 h with h0 | h0
    · linarith
    · linarith
  subst hd
  have he : e = e' := by linarith
  have hc : c = c' := mul_left_cancel₀ hk₄.ne' (by linarith)
  subst hc
  exact ⟨rfl, by linarith, rfl, rfl, he, by linarith⟩

end Domains.Biology.SystemsBiology.LckAutophosphorylation
