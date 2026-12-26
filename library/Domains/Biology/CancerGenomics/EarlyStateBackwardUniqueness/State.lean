/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Operator
public import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Forcing
import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Bounds

/-! # Strong solutions in the Hilbert sum

The exceptional times in the weak identities, Sobolev witnesses and coefficient
bounds can all be discarded at once. Time increments still hold at both endpoints.
-/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev

open MeasureTheory L2Slices Set Filter
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

noncomputable section

variable {n : ℕ} {d : Data n} {M A B C : ℝ}
local notation "ν" => volume.restrict d.Ω
local notation "τ" => volume.restrict (Ioo 0 d.T)

/-- Data for a spatial slice, including candidate coordinate and time derivatives and
bounds for the phase gradient, nutrient and chemical potential. `Slice.Good` checks the
spatial identities and bounds; `Regular` checks the time increments. -/
public structure Slice (d : Data n) where
  /-- Phase. -/
  φ : E n → ℝ
  /-- Chemical potential. -/
  μ : E n → ℝ
  /-- Nutrient. -/
  σ : E n → ℝ
  /-- Phase gradient. -/
  Dφ : Fin n → E n → ℝ
  /-- Chemical potential gradient. -/
  Dμ : Fin n → E n → ℝ
  /-- Nutrient gradient. -/
  Dσ : Fin n → E n → ℝ
  /-- Time derivative of the phase. -/
  Y : H d.Ω
  /-- Time derivative of the nutrient. -/
  W : H d.Ω
  /-- Bound for the phase partials. -/
  D : ℝ
  /-- Bound for the nutrient. -/
  B : ℝ
  /-- Bound for the chemical potential. -/
  L : ℝ

namespace Slice

variable (p : Slice d)

/-- Phase jet. -/
@[expose] public def Z := jet d.Ω p.φ p.Dφ

/-- Chemical potential jet. -/
@[expose] public def U := jet d.Ω p.μ p.Dμ

/-- Nutrient jet. -/
@[expose] public def S := jet d.Ω p.σ p.Dσ

/-- Jet of the derivative of the potential evaluated at the phase, using the chain rule. -/
@[expose] public def G := jet d.Ω (fun x => deriv d.F (p.φ x))
  (fun i x => deriv (deriv d.F) (p.φ x) * p.Dφ i x)

/-- Proliferation on a slice. -/
@[expose] public def reaction (x : E n) := proliferation d (p.φ x) (p.σ x) (p.μ x)

/-- Treatment term on the slice at `t`. -/
@[expose] public def treatment (t : ℝ) (x : E n) := d.c t x * d.h (p.φ x)

/-- The spatial hypotheses, coefficient bounds, integrability and projected equations
needed at a single time, with phase bound `M`. -/
public structure Good (M t : ℝ) : Prop where
  /-- Phase regularity. -/
  phase : IsWeakGradient d.Ω p.φ p.Dφ
  /-- Chemical potential regularity. -/
  potential : IsWeakGradient d.Ω p.μ p.Dμ
  /-- Nutrient regularity. -/
  nutrient : IsWeakGradient d.Ω p.σ p.Dσ
  /-- The phase value bound holds almost everywhere on the slice. -/
  value : ∀ᵐ x ∂ν, |p.φ x| ≤ M
  /-- Nonnegative derivative bound. -/
  d0 : 0 ≤ p.D
  /-- Each phase partial is bounded almost everywhere. -/
  grad : ∀ i, ∀ᵐ x ∂ν, |p.Dφ i x| ≤ p.D
  /-- Nonnegative nutrient bound. -/
  b0 : 0 ≤ p.B
  /-- Almost-everywhere nutrient bound. -/
  nutrient_le : ∀ᵐ x ∂ν, |p.σ x| ≤ p.B
  /-- Nonnegative chemical potential bound. -/
  l0 : 0 ≤ p.L
  /-- Almost-everywhere chemical potential bound. -/
  potential_le : ∀ᵐ x ∂ν, |p.μ x| ≤ p.L
  /-- Square-integrable reaction. -/
  reaction_mem : MemLp p.reaction 2 ν
  /-- Square-integrable treatment. -/
  treatment_mem : MemLp (p.treatment t) 2 ν
  /-- The three projected equations. -/
  eqs : Equations d.χ p.Z p.U p.S p.Y p.W (pack ν p.reaction) (pack ν (p.treatment t)) p.G.fst

end Slice

/-- A path of slices with square-integrable jets, derivatives and bounds. The slice
identities hold almost everywhere and the two integral increment identities hold everywhere
on the closed time interval. -/
public structure Regular (M : ℝ) (p : ℝ → Slice d) : Prop where
  /-- Phase path. -/
  z : MemLp (fun t => (p t).Z) 2 τ
  /-- Chemical potential path. -/
  u : MemLp (fun t => (p t).U) 2 τ
  /-- Nutrient path. -/
  s : MemLp (fun t => (p t).S) 2 τ
  /-- Potential derivative path. -/
  g : MemLp (fun t => (p t).G) 2 τ
  /-- Phase velocity. -/
  y : MemLp (fun t => (p t).Y) 2 τ
  /-- Nutrient velocity. -/
  w : MemLp (fun t => (p t).W) 2 τ
  /-- Gradient bound. -/
  grad : MemLp (fun t => (p t).D) 2 τ
  /-- Nutrient bound. -/
  nutr : MemLp (fun t => (p t).B) 2 τ
  /-- Chemical potential bound. -/
  pot : MemLp (fun t => (p t).L) 2 τ
  /-- Almost-everywhere slice conditions. -/
  good : ∀ᵐ t ∂τ, (p t).Good M t
  /-- Phase increment. -/
  phase : ∀ s ∈ Icc 0 d.T, ∀ t ∈ Icc 0 d.T,
    (p t).Z.fst - (p s).Z.fst = ∫ r in s..t, (p r).Y
  /-- Nutrient increment. -/
  nutrient : ∀ s ∈ Icc 0 d.T, ∀ t ∈ Icc 0 d.T,
    (p t).S.fst - (p s).S.fst = ∫ r in s..t, (p r).W

variable {φ₀ σ₀ : E n → ℝ} {φ μ σ : ℝ → E n → ℝ}

/-- Under the standing assumptions and controls for `P,h,F'` on `[-M,M]`, a strong
solution with phase bounded by `M` almost everywhere in space at each time in `[0,T]`
has a regular path of slices with exactly its phase and nutrient value coordinates. -/
public theorem regular_path (h : StandingAssumptions d) (hp : Control d.P M A)
    (hh : Control d.h M B) (hf : Control (deriv d.F) M C)
    (hs : IsStrongSolution d φ₀ σ₀ φ μ σ) (hv : ∀ t ∈ Icc 0 d.T, ∀ᵐ x ∂ν, |φ t x| ≤ M) :
    ∃ p : ℝ → Slice d, Regular M p ∧ ∀ t,
      (p t).Z.fst = pack ν (φ t) ∧ (p t).S.fst = pack ν (σ t) := by
  obtain ⟨_, _, _, _, _, _, _, hφ, hμ, hσ, _⟩ := hs.1
  obtain ⟨hr, hc, hG⟩ := forcing_mem h hφ.1 hμ.1 hσ.1 hv hp hh hf
  obtain ⟨Dφ, Dμ, Dσ, Y, W, hu, ha, hb, hY, hW, hY', hW', he⟩ := graph_equations h hs hr hc hG
  obtain ⟨D, hD, hd⟩ := hs.2.2.1.gradient_bound h hu
  obtain ⟨N, hN, hn⟩ := hs.2.2.2.2.2.spatial_bound h hb.1
  obtain ⟨L, hL, hl⟩ := hs.2.2.2.1.spatial_bound h ha.1
  let p (t : ℝ) : Slice d := ⟨φ t, μ t, σ t, fun i => Dφ i t, fun i => Dμ i t,
    fun i => Dσ i t, Y t, W t, D t, N t, L t⟩
  refine ⟨p, ⟨jet_mem hu.1 hu.2.1, jet_mem ha.1 ha.2.1, jet_mem hb.1 hb.2.1, ?_,
    hY, hW, hD, hN, hL, ?_, hY', hW'⟩, fun _ => ⟨rfl, rfl⟩⟩
  · exact jet_mem hG (fun i => slope_mul (d := d) hφ.1 hf hv (hu.2.1 i))
  · filter_upwards [hu.2.2, ha.2.2, hb.2.2, hd, hn, hl, ae_mem hr.prod, ae_mem hc.prod, he,
      ae_restrict_mem measurableSet_Ioo] with t h₁ h₂ h₃ ht hn' hl' hr' hc' he' hi
    exact ⟨h₁, h₂, h₃, hv t (Ioo_subset_Icc_self hi), ht.1, ht.2, hn'.1, hn'.2, hl'.1, hl'.2,
      hr', hc', he'⟩

end

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
