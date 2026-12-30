/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.TimeDerivative
import MathlibExt.Analysis.SobolevMorrey.UniformBounds

/-! # Bounds for the coefficients of the difference equations

Use pure coordinate derivatives from the space-time Sobolev hypotheses. Only the field
with four spatial derivatives and a time derivative needs a bound uniform in time.
-/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates

open MeasureTheory L2Slices Set Filter
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.BoxKernel

variable {n k : ℕ} {d : Data n} {u : ℝ → E n → ℝ} {Du : Fin n → ℝ → E n → ℝ}

local notation "ν" => volume.restrict d.Ω
local notation "τ" => volume.restrict (Ioo 0 d.T)

private lemma pure_data (hu : MemL2Hk d.Ω d.T k u) :
    ∃ g : Fin n → ℝ → E n → ℝ, MemLp (fun t => mass d.Ω (fun i => g i t)) 2 τ ∧
      ∀ᵐ t ∂τ, ∀ i, IsL2WeakDerivOn d.Ω (Pi.single i k) (u t) (g i t) := by
  choose g hg hw using fun i => hu (Pi.single i k) (by simp [Pi.single_apply])
  refine ⟨g, ?_, ae_all_iff.mpr hw⟩
  exact memLp_finsetSum (f := fun i t => (eLpNorm (g i t) 2 ν).toReal)
    Finset.univ fun i _ => mem_norm (hg i).prod

/-- Under the standing assumptions, a field in `L²(Q)` with the spatial `L²(0,T;H²)`
regularity has a nonnegative `L²` time bound on its absolute value almost everywhere
in space for almost every time. -/
public theorem MemL2Hk.spatial_bound (hu : MemL2Hk d.Ω d.T 2 u) (h : StandingAssumptions d)
    (hq : MemL2Q d.Ω d.T u) : ∃ B : ℝ → ℝ, MemLp B 2 τ ∧ ∀ᵐ t ∂τ,
      0 ≤ B t ∧ ∀ᵐ x ∂ν, |u t x| ≤ B t := by
  obtain ⟨g, hg, hw⟩ := pure_data hu
  obtain ⟨ρ, hρ, hΩ, hreg⟩ := h.c2Boundary
  have hn : n ≤ 3 := by have := h.dim; omega
  obtain ⟨C, hc, hC⟩ := approx_bound hn (hρ.of_le (by decide)) hΩ hreg h.isBounded
    zero_lt_one (by decide : 0 < 2)
  refine ⟨_, ((mem_norm hq.prod).add hg).const_mul C, ?_⟩
  filter_upwards [hw, ae_mem hq.prod] with t ht hut
  have hm := mass_nonneg d.Ω (fun i => g i t)
  have hn : 0 ≤ (eLpNorm (u t) 2 ν).toReal := ENNReal.toReal_nonneg
  refine ⟨mul_nonneg hc (add_nonneg hn hm), hC _ _ hut (le_add_of_nonneg_right hm) ?_⟩
  intro r _
  refine ⟨u t, fun i => g i t, hut, fun i => (ht i).2.1, fun i => (ht i).2.2, ?_, ?_⟩
  · rw [sub_self, eLpNorm_zero, ENNReal.toReal_zero]
    exact mul_nonneg (sq_nonneg _) (add_nonneg hn hm)
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn) (sq_nonneg _)

/-- Under the standing assumptions, if `u` has the spatial `L²(0,T;H⁴)` regularity
and `Du` is an `L²` weak gradient, a common nonnegative `L²` time bound controls all
gradient components almost everywhere in space for almost every time. -/
public theorem MemL2Hk.gradient_bound (hu : MemL2Hk d.Ω d.T 4 u) (h : StandingAssumptions d)
    (hd : IsL2H1 d.Ω d.T u Du) : ∃ B : ℝ → ℝ, MemLp B 2 τ ∧ ∀ᵐ t ∂τ,
      0 ≤ B t ∧ ∀ i, ∀ᵐ x ∂ν, |Du i t x| ≤ B t := by
  obtain ⟨g, hg, hw⟩ := pure_data hu
  obtain ⟨ρ, hρ, hΩ, hreg⟩ := h.c2Boundary
  have hn : n ≤ 3 := by have := h.dim; omega
  choose C hc hC using partial_bound hn (hρ.of_le (by decide)) hΩ hreg h.isBounded
  let B i t := C i * ((eLpNorm (Du i t) 2 ν).toReal + mass d.Ω (fun j => g j t))
  have hB (i : Fin n) : MemLp (B i) 2 τ :=
    ((mem_norm (hd.2.1 i).prod).add hg).const_mul (C i)
  refine ⟨_, memLp_finsetSum Finset.univ (fun i _ => hB i), ?_⟩
  filter_upwards [hw, hd.2.2] with t ht hu'
  have hpos (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ B i t :=
    mul_nonneg (hc i) (add_nonneg ENNReal.toReal_nonneg (mass_nonneg _ _))
  refine ⟨Finset.sum_nonneg hpos, fun i => ?_⟩
  have he := hC i (u t) (Du i t) (fun j => g j t) hu'.1 (hu'.2 i).1 (hu'.2 i).2
    (fun j => (ht j).2.1) (fun j => (ht j).2.2)
  exact he.mono fun x hx => hx.trans (Finset.single_le_sum hpos (Finset.mem_univ i))

/-- Under the standing assumptions, a field with the spatial `L²(0,T;H⁴)` regularity,
continuous in `L²` on `[0,T]` with an `L²` weak time derivative, has a single nonnegative
bound almost everywhere in space for each time, endpoints included. -/
public theorem MemL2Hk.uniform_bound (hu : MemL2Hk d.Ω d.T 4 u) (h : StandingAssumptions d)
    (hc : IsL2Continuous d.Ω d.T u) (ht : HasL2TimeDeriv d.Ω d.T u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 d.T, ∀ᵐ x ∂ν, |u t x| ≤ C := by
  obtain ⟨g, hg, hweak⟩ := pure_data hu
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn_pack
  obtain ⟨D, hD, hmod⟩ := ht.modulus h.isOpen h.T_pos hc
  obtain ⟨ρ, hρ, hΩ, hreg⟩ := h.c2Boundary
  have hn : n ≤ 3 := by have := h.dim; omega
  refine MathlibExt.Analysis.BoxKernel.uniform_bound hn (hρ.of_le (by decide)) hΩ hreg
    h.isBounded h.T_pos (M := |M|) (abs_nonneg _) hD (fun t h => (hc t h).1) ?_ hmod ?_ hg
  · intro t ht
    have hx := hM t ht
    rw [pack_eq (hc t ht).1, Lp.norm_toLp] at hx
    exact hx.trans (le_abs_self _)
  · exact hweak.mono fun t h i => (h i).2

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
