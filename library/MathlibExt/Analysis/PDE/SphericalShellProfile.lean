/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import MathlibExt.Analysis.PDE.HarmonicDecay
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall
import MathlibExt.Analysis.InnerProductSpace.NewtonianKernel

/-!
# The radial harmonic profile between two isothermal spheres

For radii `0 < a < b` and temperatures `Tᵢ`, `Tₒ`, the radial profile
`T r = Tᵢ + (Tᵢ - Tₒ) * (a * b / (r * (b - a)) - b / (b - a))` gives a function `u x = T ‖x‖` on
three-dimensional space that is harmonic on the spherical shell `a < ‖x‖ < b`, continuous on its
closure, equal to `Tᵢ` on the inner sphere and to `Tₒ` on the outer one.

Space is main's `MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted.Rn`, the
shell is `Metric.ball 0 b \ Metric.closedBall 0 a`, and harmonicity is main's coordinate notion
`MathlibExt.Analysis.AMR22Problem3027Wanted.IsHarmonicOn`: twice continuously differentiable,
with the sum of the second derivatives along the standard basis vectors equal to zero.
`InnerProductSpace.HarmonicOnNhd.isHarmonicOn` passes to it from Mathlib's
`InnerProductSpace.HarmonicOnNhd`, through Mathlib's
`InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis` for the standard basis.

The profile is a constant plus a multiple of `1 / ‖x‖`, which is harmonic away from the origin
by main's
`MathlibExt.Analysis.Calculus.NormPowTwoSubDimHarmonicWanted.harmonicOnNhd_one_div_norm_pow_sub_two`
in dimension three; constants are harmonic (`InnerProductSpace.harmonicOnNhd_const`), and
harmonicity is kept by sums and scalar multiples. The formula `T ‖x‖` is used on all of space;
it is continuous away from the origin, so on the closed shell.
-/

@[expose] public section

open Metric InnerProductSpace Laplacian
open MathlibExt.Analysis.AMR22Problem3027Wanted (IsHarmonicOn)
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)
open MathlibExt.Analysis.Calculus.NormPowTwoSubDimHarmonicWanted
  (harmonicOnNhd_one_div_norm_pow_sub_two)

namespace InnerProductSpace.HarmonicOnNhd

/-- **Harmonic in Mathlib's sense is harmonic in coordinates.** A real function on $\mathbb{R}^n$
that is harmonic on a neighbourhood of every point of a set $s$ is twice continuously
differentiable on $s$, and at every point of $s$ the sum of its second derivatives along the
standard basis vectors vanishes.

Source: derived here. -/
theorem isHarmonicOn {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (h : HarmonicOnNhd f s) : IsHarmonicOn s f := by
  refine ⟨h.contDiffOn, fun x hx => ?_⟩
  have hΔ : Δ f x = 0 := (h x hx).2.eq_of_nhds
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin n) ℝ)] at hΔ
  simpa [EuclideanSpace.basisFun_apply] using hΔ

end InnerProductSpace.HarmonicOnNhd

namespace MathlibExt.Analysis.PDE.SphericalShellProfile

/-- **The radial harmonic profile between two isothermal spheres.** Let $0 < a < b$, let
$T_i, T_o \in \mathbb{R}$, and let $\Omega = \{x \in \mathbb{R}^3 : a < |x| < b\}$. Put
$$T(r) = T_i + (T_i - T_o)\left(\frac{ab}{r(b - a)} - \frac{b}{b - a}\right).$$
Then $u(x) = T(|x|)$ is harmonic on $\Omega$, extends continuously to the closure of $\Omega$, and
takes the value $T_i$ where $|x| = a$ and the value $T_o$ where $|x| = b$.

The formula $T(|x|)$ is taken on all of $\mathbb{R}^3$; its restriction to the closure of
$\Omega$ is the continuous extension.

Source: [J. H. Lienhard V and J. H. Lienhard IV, *A Heat Transfer Textbook* (sixth edition,
version 6.00, §5.7, Example 5.10, p. 243; p. 244, for the steady Laplace
equation)][lienhard2024heat] (not read; unverified). -/
theorem radial_profile_between_spheres {a b Ti To : ℝ} (ha : 0 < a) (hab : a < b) :
    let Ω : Set (Rn 3) := ball 0 b \ closedBall 0 a
    let T : ℝ → ℝ := fun r => Ti + (Ti - To) * (a * b / (r * (b - a)) - b / (b - a))
    let u : Rn 3 → ℝ := fun x => T ‖x‖
    IsHarmonicOn Ω u ∧ ContinuousOn u (closure Ω) ∧
      (∀ x : Rn 3, ‖x‖ = a → u x = Ti) ∧ (∀ x : Rn 3, ‖x‖ = b → u x = To) := by
  intro Ω T u
  have hba : b - a ≠ 0 := by linarith
  set c₀ : ℝ := Ti - (Ti - To) * (b / (b - a)) with hc₀
  set c₁ : ℝ := (Ti - To) * (a * b / (b - a)) with hc₁
  have hu : u = fun x => c₀ + c₁ * (1 / ‖x‖ ^ (3 - 2)) := by
    funext x
    have e : a * b / (‖x‖ * (b - a)) = a * b / (b - a) * (1 / ‖x‖ ^ (3 - 2)) := by
      rw [show (3 : ℕ) - 2 = 1 from rfl, pow_one, mul_comm ‖x‖ (b - a), ← div_div,
        mul_one_div]
    simp only [u, T]
    rw [e, hc₀, hc₁]
    ring
  have hsub : Ω ⊆ {0}ᶜ := by
    intro x hx
    have : a < ‖x‖ := by simpa using hx.2
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    simp at this
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hu]
    have hK := harmonicOnNhd_one_div_norm_pow_sub_two (m := 3) (by norm_num)
    have h2 : HarmonicOnNhd (fun x : Rn 3 => c₀ + c₁ * (1 / ‖x‖ ^ (3 - 2))) {0}ᶜ :=
      (harmonicOnNhd_const c₀).add (hK.const_smul (c := c₁))
    exact (h2.mono hsub).isHarmonicOn
  · have hcl : closure Ω ⊆ {x : Rn 3 | a ≤ ‖x‖} :=
      closure_minimal (fun x hx => le_of_lt (by simpa using hx.2))
        (isClosed_le continuous_const continuous_norm)
    intro x hx
    have hxa : a ≤ ‖x‖ := hcl hx
    have hden : ‖x‖ * (b - a) ≠ 0 := mul_ne_zero (by linarith) hba
    refine ContinuousAt.continuousWithinAt ?_
    simp only [u, T]
    fun_prop (disch := exact hden)
  · intro x hx
    simp only [u, T]
    rw [hx]
    field_simp
    ring
  · intro x hx
    have hb : b ≠ 0 := by linarith
    simp only [u, T]
    rw [hx]
    field_simp
    ring

end MathlibExt.Analysis.PDE.SphericalShellProfile
