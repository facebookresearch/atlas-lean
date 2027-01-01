/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.SmallEquilibriumBranch.Assembly
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Small-tumour equilibrium phases

The stationary branch determines the mass from the kill level. Multiplying the positive
principal profile by the ratio of this mass to its first moment then gives the desired
size distribution. The potential scales by the negative response amplitude.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
open SmallEquilibriumBranch.Assembly

noncomputable section
namespace WantedExt.Biology.SmallTumourEquilibriumWanted

variable {d : ℕ} {m : ImmuneModel d} {μ ℓ I : ℝ} {C R : Space d → ℝ}

private lemma phase (hm : Admissible m) (hΦ : IsPotential m) (hμ : 0 < μ)
    (hs : Stationary m μ ℓ C R I) {A : GrowthFragmentation} {N : ℝ → ℝ}
    (he : PrincipalEigenpair A ℓ N) :
    EquilibriumPhase m A μ (fun z => μ / (∫ y in Ioo 0 A.b, y * N y) * N z) C R I := by
  obtain ⟨_, hd, _, hN, hc, hn, hp, _, _, hi, hmom, hq⟩ := he
  let t := μ / ∫ y in Ioo 0 A.b, y * N y
  have ht := div_pos hμ hmom
  have hkill : (∫ x in m.Ω, m.δ x * C x) = ℓ := hs.2.2.2.2.2.2.2.2.2
  have hm' (z : ℝ) : z * (t * N z) = t * (z * N z) := mul_left_comm _ _ _
  have hmass : (∫ z in Ioo 0 A.b, z * (t * N z)) = μ := by
    simp_rw [hm']
    rw [integral_const_mul, div_mul_cancel₀ _ hmom.ne']
  refine ⟨hμ, hN.const_mul t, continuousWithinAt_const.mul hc, by simp [hn],
    fun z hz => mul_pos ht (hp z hz), ?_, hmass, by rwa [hkill], ?_, ?_, ?_⟩
  · exact (hi.const_mul t).congr (Eventually.of_forall fun z => (hm' z).symm)
  · intro z hz
    have hder : DifferentiableAt ℝ (fun y => A.V y * N y) z :=
      (hd.differentiableAt (isOpen_Ioo.mem_nhds hz)).mul
      (hN.differentiableAt (isOpen_Ioo.mem_nhds hz))
    have hlin : A.Q (fun y => t * N y) = t • A.Q N := map_smul A.Q t N
    change deriv (fun y => A.V y * (t * N y)) z - A.Q (fun y => t * N y) z +
      t * N z * (∫ x in m.Ω, m.δ x * C x) = 0
    rw [hkill, hlin, Pi.smul_apply, smul_eq_mul, show (fun y => A.V y * (t * N y)) =
      (fun y => t * (A.V y * N y)) by funext y; ring, deriv_const_mul t hder]
    linear_combination t * hq z hz
  · intro x hx
    have H := domain hm
    have heq : (fun y => m.K y • gradient (fun w => -m.f μ * m.Φ w) y) =ᶠ[𝓝 x]
        (-m.f μ) • (fun y => m.K y • gradient m.Φ y) := by
      filter_upwards [H.op.mem_nhds hx] with y hy
      have hΦ' := (hΦ.1.contDiffAt (mem_of_superset (H.op.mem_nhds hy) subset_closure))
        |>.differentiableAt (by norm_num)
      rw [gradient, fderiv_const_mul hΦ' _, map_smulₛₗ, Pi.smul_apply, smul_comm]
      simp [gradient]
    have hK := hm.2.2.2.1 m.K (by simp)
    have hx' := mem_of_superset (H.op.mem_nhds hx) subset_closure
    have hG := SmallEquilibriumBranch.Classical.gradient_c1 H.op
      ((hΦ.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).mono subset_closure)
    have hf : DifferentiableAt ℝ (fun y => m.K y • gradient m.Φ y) x :=
      ((hK.contDiffAt hx').differentiableAt (by norm_num)).smul
      ((hG.contDiffAt (H.op.mem_nhds hx)).differentiableAt one_ne_zero)
    rw [← hΦ.2.1 x hx]
    unfold fluxDivergence
    rw [heq.fderiv_eq, fderiv_const_smul hf]
    simp [Finset.mul_sum]
  · intro x hx
    have H := domain hm
    have hx' := frontier_subset_closure hx
    have hd := (hΦ.1 x hx').differentiableWithinAt (by norm_num)
    rw [gradientWithin, fderivWithin_const_mul (H.unique _ hx') hd, map_smulₛₗ, smul_comm,
      real_inner_smul_left]
    change _ * ⟪m.K x • gradientWithin m.Φ (closure m.Ω) x, m.ν x⟫ = 0
    rw [hΦ.2.2 x hx, mul_zero]

/-- Small-tumour equilibrium phases: a positive kill threshold admits a positive, increasing mass
branch and stationary immune fields. Mass uniqueness is local: among masses in `(0, μStar)` with
classical positive stationary fields. No uniqueness of the field tuple is asserted. For a
mass-conserving growth-fragmentation operator with positive normalized principal profile `N`, a
principal eigenvalue below the threshold gives an equilibrium with size profile
`μ̄₁(lambda) N / ∫ z N` and mass `μ̄₁(lambda)`. This refinement uses `EquilibriumPhase`, which is
specialized to zero protumour growth enhancement (`b₁ = 0`).

This is a classical formulation with an explicit bounded connected domain, locally `C³`
boundary, `C²` spatial coefficients, responses `C²` only on some `[0, ε]` with `ε > 0`,
`C³` potential, and uniform positive diffusion. These regularity assumptions specify the
solution class; they are additional to the terse statement. Responses remain nonnegative
and nondecreasing on the entire nonnegative half-line, permitting the source's threshold
cytokine law with a kink at positive mass. Size profiles are differentiable on `(0, b)` and
right-continuous at zero; no finite derivative of the growth rate at zero is required,
so the source's Gompertz growth law is permitted. The positive radius `μStar` specifies
the neighbourhood of the small-tumour result. Nonzero activation and kill weights are
continuous and positive somewhere in the interior. The nonnegative, nonzero kill-weight
condition is needed by the source's proof although omitted from its Theorem 1.
At zero, response derivatives are taken within the nonnegative mass half-line.

Source: K. Atsou, F. Anjuère, V. M. Braud and T. Goudon, "A size and space structured model of
tumor growth describes a key role for protumor immune cells in breaking equilibrium states
in tumorigenesis", PLoS ONE (2021), e0259291, equations (12), (21)–(23), Theorem 1,
https://doi.org/10.1371/journal.pone.0259291. -/
public theorem smallTumour_equilibrium_exists (d : ℕ) (m : ImmuneModel d)
    (hm : Admissible m) (hΦ : IsPotential m) :
    ∃ ℓStar μStar : ℝ, 0 < ℓStar ∧ 0 < μStar ∧ ∃ μBar : ℝ → ℝ,
      StrictMonoOn μBar (Ioo 0 ℓStar) ∧
      (∀ ℓ ∈ Ioo 0 ℓStar, μBar ℓ ∈ Ioo 0 μStar ∧
        ∃ C C_r : Space d → ℝ, ∃ I : ℝ, Stationary m (μBar ℓ) ℓ C C_r I ∧
          ∀ μ ∈ Ioo 0 μStar,
            (∃ C' C_r' : Space d → ℝ, ∃ I' : ℝ, Stationary m μ ℓ C' C_r' I') →
            μ = μBar ℓ) ∧
      ∀ (A : GrowthFragmentation) (lambda : ℝ) (N : ℝ → ℝ),
        MassConserving A → PrincipalEigenpair A lambda N → lambda ∈ Ioo 0 ℓStar →
        ∃ C C_r : Space d → ℝ, ∃ I : ℝ, Stationary m (μBar lambda) lambda C C_r I ∧
          EquilibriumPhase m A (μBar lambda)
            (fun z => μBar lambda / (∫ y in Ioo 0 A.b, y * N y) * N z) C C_r I := by
  obtain ⟨L, M, hL, hM, b, hb, h⟩ := selection hm hΦ
  refine ⟨L, M, hL, hM, b, hb, h, ?_⟩
  intro A l N _ he hl
  obtain ⟨hμ, C, R, I, hs, _⟩ := h l hl
  exact ⟨C, R, I, hs, phase hm hΦ hμ.1 hs he⟩

end WantedExt.Biology.SmallTumourEquilibriumWanted
