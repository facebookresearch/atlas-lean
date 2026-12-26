/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Stommel's barotropic gyre equation

The solution predicate of Stommel's boundary-value problem on a rectangular beta-plane basin
`[0, Lx] × [0, Ly]`: a streamfunction is `C²` on the closed basin, satisfies
`r * Δψ + β * ∂ₓψ = curl τ / ρ₀` in the interior and vanishes on the four walls.

The partial derivatives are derivatives within the coordinate intervals of the slices. For a
function that is `C¹` on the closed basin they equal its derivative within the basin applied to
the coordinate directions, and so are continuous on the closed basin. The zero-drag balance
`β * ∂ₓψ = curl τ / ρ₀`, given in the interior, then holds on the whole basin, and integrating it
along each latitude, boundary latitudes included, gives a vanishing zonal stress-curl integral
when `ψ` vanishes on the east and west walls.
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace EarthScience

variable {Lx Ly : ℝ}

/-- The zonal slice derivative of a `C¹` function on the basin is its derivative within the
basin in the direction `(1, 0)`. -/
private lemma stommel_derivWithin_slice_fst {g : ℝ × ℝ → ℝ} (hLx : 0 < Lx)
    (hg : ContDiffOn ℝ 1 g (Icc 0 Lx ×ˢ Icc 0 Ly)) {a b : ℝ} (ha : a ∈ Icc 0 Lx)
    (hb : b ∈ Icc 0 Ly) :
    derivWithin (fun x => g (x, b)) (Icc 0 Lx) a =
      fderivWithin ℝ g (Icc 0 Lx ×ˢ Icc 0 Ly) (a, b) (1, 0) := by
  have hd : DifferentiableWithinAt ℝ g (Icc 0 Lx ×ˢ Icc 0 Ly) (a, b) :=
    hg.differentiableOn one_ne_zero (a, b) ⟨ha, hb⟩
  have hl : HasDerivWithinAt (fun x : ℝ => (x, b)) ((1 : ℝ), (0 : ℝ)) (Icc 0 Lx) a :=
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a b)).hasDerivWithinAt
  have hc := hd.hasFDerivWithinAt.comp_hasDerivWithinAt a hl
    (show MapsTo (fun x : ℝ => (x, b)) (Icc 0 Lx) (Icc 0 Lx ×ˢ Icc 0 Ly) from
      fun x hx => ⟨hx, hb⟩)
  exact hc.derivWithin (uniqueDiffOn_Icc hLx a ha)

/-- The meridional slice derivative of a `C¹` function on the basin is its derivative within the
basin in the direction `(0, 1)`. -/
private lemma stommel_derivWithin_slice_snd {g : ℝ × ℝ → ℝ} (hLy : 0 < Ly)
    (hg : ContDiffOn ℝ 1 g (Icc 0 Lx ×ˢ Icc 0 Ly)) {a b : ℝ} (ha : a ∈ Icc 0 Lx)
    (hb : b ∈ Icc 0 Ly) :
    derivWithin (fun y => g (a, y)) (Icc 0 Ly) b =
      fderivWithin ℝ g (Icc 0 Lx ×ˢ Icc 0 Ly) (a, b) (0, 1) := by
  have hd : DifferentiableWithinAt ℝ g (Icc 0 Lx ×ˢ Icc 0 Ly) (a, b) :=
    hg.differentiableOn one_ne_zero (a, b) ⟨ha, hb⟩
  have hl : HasDerivWithinAt (fun y : ℝ => (a, y)) ((0 : ℝ), (1 : ℝ)) (Icc 0 Ly) b :=
    ((hasDerivAt_const b a).prodMk (hasDerivAt_id b)).hasDerivWithinAt
  have hc := hd.hasFDerivWithinAt.comp_hasDerivWithinAt b hl
    (show MapsTo (fun y : ℝ => (a, y)) (Icc 0 Ly) (Icc 0 Lx ×ˢ Icc 0 Ly) from
      fun y hy => ⟨ha, hy⟩)
  exact hc.derivWithin (uniqueDiffOn_Icc hLy b hb)

/-- The zonal slice derivative of a `C¹` function on the basin is continuous on the basin. -/
private lemma stommel_continuousOn_slice_fst {g : ℝ × ℝ → ℝ} (hLx : 0 < Lx)
    (hLy : 0 < Ly) (hg : ContDiffOn ℝ 1 g (Icc 0 Lx ×ˢ Icc 0 Ly)) :
    ContinuousOn (fun p : ℝ × ℝ => derivWithin (fun x => g (x, p.2)) (Icc 0 Lx) p.1)
      (Icc 0 Lx ×ˢ Icc 0 Ly) := by
  have hu : UniqueDiffOn ℝ (Icc 0 Lx ×ˢ Icc 0 Ly) :=
    UniqueDiffOn.prod (uniqueDiffOn_Icc hLx) (uniqueDiffOn_Icc hLy)
  refine ((hg.continuousOn_fderivWithin hu le_rfl).clm_apply
    (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  exact stommel_derivWithin_slice_fst hLx hg ha hb

/-- The meridional slice derivative of a `C¹` function on the basin is continuous on the
basin. -/
private lemma stommel_continuousOn_slice_snd {g : ℝ × ℝ → ℝ} (hLx : 0 < Lx)
    (hLy : 0 < Ly) (hg : ContDiffOn ℝ 1 g (Icc 0 Lx ×ˢ Icc 0 Ly)) :
    ContinuousOn (fun p : ℝ × ℝ => derivWithin (fun y => g (p.1, y)) (Icc 0 Ly) p.2)
      (Icc 0 Lx ×ˢ Icc 0 Ly) := by
  have hu : UniqueDiffOn ℝ (Icc 0 Lx ×ˢ Icc 0 Ly) :=
    UniqueDiffOn.prod (uniqueDiffOn_Icc hLx) (uniqueDiffOn_Icc hLy)
  refine ((hg.continuousOn_fderivWithin hu le_rfl).clm_apply
    (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  exact stommel_derivWithin_slice_snd hLy hg ha hb

/-- The derivative within a set of a function vanishing on it vanishes at its points. -/
private lemma stommel_derivWithin_eq_zero {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} (hf : EqOn f 0 s)
    (hx : x ∈ s) : derivWithin f s x = 0 := by
  rw [derivWithin_congr hf (hf hx)]
  simp

/-- Stommel's barotropic gyre boundary-value problem on a rectangular beta-plane basin:
`Lx, Ly, H, ρ₀, β > 0`, smooth horizontal surface stress `τ`, and positive Rayleigh drag `r`.
Coordinates are eastward `x`, northward `y`, and upward `z`; `H` is the constant ocean depth.
The missing data is a solution predicate, with its defining equation and refinements, rather
than a streamfunction solution. A solution is `C²` on the closed basin, satisfies
`r * Δψ + β * ∂ₓψ = (∂ₓτʸ - ∂ᵧτˣ) / ρ₀` in its interior, and is zero on all four walls.
Transport `(-∂ᵧψ, ∂ₓψ, 0)` then has zero normal component on each wall.

The predicate also includes zero drag. For a fixed streamfunction the operator tends to
`β * ∂ₓψ` as `r → 0⁺`; this states an operator limit, without requiring convergence of
solutions. A zero-drag solution satisfies interior Sverdrup balance and transport, and its
zonal stress-curl integral must vanish at every latitude if both east and west walls are zero.
Derivatives at the basin boundary are taken within the coordinate intervals.

Sources: H. Stommel, *The westward intensification of wind-driven ocean currents*,
Trans. AGU 29(2) (1948), 202–206, DOI:10.1029/TR029i002p00202;
G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed. (2017), Section 19.1,
DOI:10.1017/9781107588417; J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed. (1987),
Section 5.5, DOI:10.1007/978-1-4612-4650-3. -/
@[nolint unusedArguments]
def stommelGyreEquation (Lx Ly H ρ₀ β : ℝ)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hH : 0 < H) (hρ : 0 < ρ₀) (hβ : 0 < β)
    (τ : ℝ × ℝ → Fin 3 → ℝ)
    (hτ : ContDiffOn ℝ ∞ τ (Icc 0 Lx ×ˢ Icc 0 Ly))
    (hτz : ∀ p ∈ Icc 0 Lx ×ˢ Icc 0 Ly, τ p 2 = 0) :
    let basin := Icc 0 Lx ×ˢ Icc 0 Ly
    let interior := Ioo 0 Lx ×ˢ Ioo 0 Ly
    let dx : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun φ p =>
      derivWithin (fun x => φ (x, p.2)) (Icc 0 Lx) p.1
    let dy : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun φ p =>
      derivWithin (fun y => φ (p.1, y)) (Icc 0 Ly) p.2
    let lap : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun ψ p => dx (dx ψ) p + dy (dy ψ) p
    let curl : ℝ × ℝ → ℝ := fun p => dx (fun q => τ q 1) p - dy (fun q => τ q 0) p
    let transport : (ℝ × ℝ → ℝ) → ℝ × ℝ → Fin 3 → ℝ := fun ψ p =>
      ![-dy ψ p, dx ψ p, 0]
    { Sol : ℝ → (ℝ × ℝ → ℝ) → Prop //
      (∀ r ψ, Sol r ψ ↔
        0 ≤ r ∧ ContDiffOn ℝ 2 ψ basin ∧
        (∀ p ∈ interior, r * lap ψ p + β * dx ψ p = curl p / ρ₀) ∧
        (∀ y ∈ Icc 0 Ly, ψ (0, y) = 0 ∧ ψ (Lx, y) = 0) ∧
        (∀ x ∈ Icc 0 Lx, ψ (x, 0) = 0 ∧ ψ (x, Ly) = 0)) ∧
      (∀ r, 0 < r → ∀ ψ, Sol r ψ →
        (∀ y ∈ Icc 0 Ly, transport ψ (0, y) 0 = 0 ∧ transport ψ (Lx, y) 0 = 0) ∧
        (∀ x ∈ Icc 0 Lx, transport ψ (x, 0) 1 = 0 ∧ transport ψ (x, Ly) 1 = 0)) ∧
      (∀ ψ p, p ∈ interior →
        Filter.Tendsto (fun r : ℝ => r * lap ψ p + β * dx ψ p)
          (nhdsWithin 0 (Ioi 0)) (nhds (β * dx ψ p))) ∧
      (∀ ψ, Sol 0 ψ → ∀ p ∈ interior,
        β * transport ψ p 1 = curl p / ρ₀ ∧ transport ψ p 1 = curl p / (ρ₀ * β)) ∧
      (∀ ψ, ContDiffOn ℝ 2 ψ basin →
        (∀ p ∈ interior, β * dx ψ p = curl p / ρ₀) →
        (∀ y ∈ Icc 0 Ly, ψ (0, y) = 0 ∧ ψ (Lx, y) = 0) →
        ∀ y ∈ Icc 0 Ly, ∫ x in (0 : ℝ)..Lx, curl (x, y) = 0) } := by
  intro basin interior dx dy lap curl transport
  refine ⟨fun r ψ => 0 ≤ r ∧ ContDiffOn ℝ 2 ψ basin ∧
      (∀ p ∈ interior, r * lap ψ p + β * dx ψ p = curl p / ρ₀) ∧
      (∀ y ∈ Icc 0 Ly, ψ (0, y) = 0 ∧ ψ (Lx, y) = 0) ∧
      (∀ x ∈ Icc 0 Lx, ψ (x, 0) = 0 ∧ ψ (x, Ly) = 0),
    fun _ _ => Iff.rfl, ?_, ?_, ?_, ?_⟩
  · -- No normal transport through the walls: `ψ` vanishes along each wall.
    rintro r - ψ ⟨-, -, -, hEW, hSN⟩
    refine ⟨fun y hy => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
    · have : dy ψ (0, y) = 0 :=
        stommel_derivWithin_eq_zero (fun y' hy' => (hEW y' hy').1) hy
      simp [transport, this]
    · have : dy ψ (Lx, y) = 0 :=
        stommel_derivWithin_eq_zero (fun y' hy' => (hEW y' hy').2) hy
      simp [transport, this]
    · have : dx ψ (x, 0) = 0 :=
        stommel_derivWithin_eq_zero (fun x' hx' => (hSN x' hx').1) hx
      simp [transport, this]
    · have : dx ψ (x, Ly) = 0 :=
        stommel_derivWithin_eq_zero (fun x' hx' => (hSN x' hx').2) hx
      simp [transport, this]
  · -- The operator is affine in `r`, so it tends to its drag-free value.
    intro ψ p _
    have hc : Continuous fun r : ℝ => r * lap ψ p + β * dx ψ p := by fun_prop
    have h0 := hc.tendsto 0
    simp only [zero_mul, zero_add] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · -- Zero drag: Sverdrup balance and transport.
    rintro ψ ⟨-, -, heq, -, -⟩ p hp
    have h := heq p hp
    simp only [zero_mul, zero_add] at h
    have h1 : transport ψ p 1 = dx ψ p := by simp [transport]
    have h' := (eq_div_iff hρ.ne').1 h
    refine ⟨by rw [h1, h], ?_⟩
    rw [h1, eq_div_iff (mul_pos hρ hβ).ne', ← h']
    ring
  · -- The balance extends to the closed basin by continuity, and integrates to zero.
    intro ψ hψ heq hEW y hy
    have hψ1 : ContDiffOn ℝ 1 ψ basin := hψ.of_le (by norm_num)
    have hτ1 : ∀ i, ContDiffOn ℝ 1 (fun q => τ q i) basin := fun i =>
      (contDiffOn_pi.1 hτ i).of_le (by exact_mod_cast le_top)
    have hsub : interior ⊆ basin := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    have hcl : basin ⊆ closure interior := by
      simp only [basin, interior, closure_prod_eq, closure_Ioo hLx.ne, closure_Ioo hLy.ne,
        subset_refl]
    have hdx : ContinuousOn (dx ψ) basin := stommel_continuousOn_slice_fst hLx hLy hψ1
    have hc1 := stommel_continuousOn_slice_fst (g := fun q => τ q 1) hLx hLy (hτ1 1)
    have hc2 := stommel_continuousOn_slice_snd (g := fun q => τ q 0) hLx hLy (hτ1 0)
    have hcurl : ContinuousOn curl basin := hc1.sub hc2
    have heq' : EqOn (fun p => β * dx ψ p) (fun p => curl p / ρ₀) interior :=
      fun p hp => heq p hp
    have hl : ContinuousOn (fun p => β * dx ψ p) basin := continuousOn_const.mul hdx
    have hr : ContinuousOn (fun p => curl p / ρ₀) basin := hcurl.div_const ρ₀
    have hall : EqOn (fun p => β * dx ψ p) (fun p => curl p / ρ₀) basin :=
      heq'.of_subset_closure hl hr hsub hcl
    have hslice : ContDiffOn ℝ 1 (fun x => ψ (x, y)) (Icc 0 Lx) :=
      hψ1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx => ⟨hx, hy⟩
    calc ∫ x in (0 : ℝ)..Lx, curl (x, y)
        = ∫ x in (0 : ℝ)..Lx, ρ₀ * β * derivWithin (fun x => ψ (x, y)) (Icc 0 Lx) x := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [uIcc_of_le hLx.le] at hx
          have h := hall (show ((x, y) : ℝ × ℝ) ∈ basin from ⟨hx, hy⟩)
          simp only at h
          rw [eq_div_iff hρ.ne'] at h
          rw [← h]
          ring
      _ = ρ₀ * β * (ψ (Lx, y) - ψ (0, y)) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hslice hLx.le]
      _ = 0 := by rw [(hEW y hy).1, (hEW y hy).2]; ring

end EarthScience
