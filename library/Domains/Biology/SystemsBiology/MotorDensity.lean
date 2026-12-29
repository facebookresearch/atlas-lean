/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Motor density and flux matching on a microtubule

The continuum model here uses the attachment and detachment conventions of `MFALK`,
with a single rate of each kind throughout the filament. The interface data are candidate
one-sided densities, not a convergence assertion for the positive-spacing problem.

The model and branch choices follow the ATLAS roadmap, *Outer solution and shock location
for motor density on a microtubule*, Mean-field model and Defective region. The identities
below are derived here.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace MFALK.MotorDensity

/-- **Exclusion current.** At constant motility $v$ and density $r$ the reduced motor
current is $vr(1-r)$. The polynomial is defined for all real inputs. -/
def flux (v r : ℝ) : ℝ := v * r * (1 - r)

/-- **Steady transport on one segment.** On a nondegenerate interval $[l,u]$ with
motility $v>0$, spacing $ε≥0$ and rates $Ω_A>Ω_D≥0$, the density $ρ$ and current $J$
are continuous, with $0≤ρ<1$. In the interior both derivatives exist and satisfy
$J=vρ(1-ρ)-εvρ'/2$ and $J'=Ω_A-(Ω_A+Ω_D)ρ$. The endpoints are free. -/
def IsSteadyOn (attach detach v ε l u : ℝ) (ρ J : ℝ → ℝ) : Prop :=
  l < u ∧ 0 < v ∧ 0 ≤ ε ∧ 0 ≤ detach ∧ detach < attach ∧
    ContinuousOn ρ (Icc l u) ∧ ContinuousOn J (Icc l u) ∧ MapsTo ρ (Icc l u) (Ico 0 1) ∧
    ∀ x ∈ Ioo l u, (∃ d, HasDerivAt ρ d x ∧ J x = flux v (ρ x) - ε * v * d / 2) ∧
      HasDerivAt J (attach - (attach + detach) * ρ x) x

/-- **Outer density on a homogeneous filament.** For length $ℓ>0$ and fixed entry and
exit parameters $α,β$, the densities $ρ_ε$ solve the steady segment problem with
motility $v$ and rates $Ω_A,Ω_D$ for all sufficiently small positive $ε$, with boundary
values $α$ and $1-β$. Their pointwise limit as $ε$ decreases to zero on the whole closed
interval is $ρ₀$. -/
def IsHomogeneousOuter (attach detach v ℓ α β : ℝ) (ρ : ℝ → ℝ → ℝ) (ρ₀ : ℝ → ℝ) : Prop :=
  0 < ℓ ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ ε 0 = α ∧ ρ ε ℓ = 1 - β ∧
    ∃ J, IsSteadyOn attach detach v ε 0 ℓ (ρ ε) J) ∧
    ∀ x ∈ Icc 0 ℓ, Tendsto (fun ε => ρ ε x) (𝓝[>] 0) (𝓝 (ρ₀ x))

/-- **Endpoint values of an outer density.** For a homogeneous outer density on $[0,ℓ]$
with entry and exit parameters $α,β$, the values at the two endpoints are $α$ and $1-β$.
This does not assert continuity there. -/
theorem IsHomogeneousOuter.endpoints {attach detach v ℓ α β : ℝ} {ρ : ℝ → ℝ → ℝ} {ρ₀ : ℝ → ℝ}
    (h : IsHomogeneousOuter attach detach v ℓ α β ρ ρ₀) : ρ₀ 0 = α ∧ ρ₀ ℓ = 1 - β := by
  obtain ⟨hℓ, he, ht⟩ := h
  exact ⟨tendsto_nhds_unique (ht 0 (left_mem_Icc.mpr hℓ.le))
      (tendsto_const_nhds.congr' (he.mono fun _ hε => hε.1.symm)),
    tendsto_nhds_unique (ht ℓ (right_mem_Icc.mpr hℓ.le))
      (tendsto_const_nhds.congr' (he.mono fun _ hε => hε.2.1.symm))⟩

/-- **Steady transport across a defect.** For positive spacing on the unit filament,
use the segment equations on $[0,x₀]$ and $[x₀,1]$ with the same rates $Ω_A>Ω_D≥0$,
positive motilities $v_L,v_R$ and $0<x₀<1$. Density and current are continuous across
$x₀$, but the density slopes need not agree. The end densities are $α$ and $1-β$. -/
def IsDefectSolution (attach detach vL vR ε x₀ α β : ℝ) (ρ J : ℝ → ℝ) : Prop :=
  0 < ε ∧ ρ 0 = α ∧ ρ 1 = 1 - β ∧ IsSteadyOn attach detach vL ε 0 x₀ ρ J ∧
    IsSteadyOn attach detach vR ε x₀ 1 ρ J

/-- **Anchored reduced branch.** For $Ω_A>Ω_D≥0$ and $v>0$, the continuous density
$g:[l,u]→[0,1)$ takes value $a$ at $s∈[l,u]$, where $l<u$. On the open interval it
has a derivative satisfying $v(1-2g)g'=Ω_A-(Ω_A+Ω_D)g$. For $a=1/2$ the branch to
the left of $s$ is above half density. No derivative is required at either endpoint. -/
def IsReducedBranch (attach detach v l u s a : ℝ) (g : ℝ → ℝ) : Prop :=
  l < u ∧ 0 < v ∧ 0 ≤ detach ∧ detach < attach ∧ s ∈ Icc l u ∧ g s = a ∧
    ContinuousOn g (Icc l u) ∧ MapsTo g (Icc l u) (Ico 0 1) ∧
    (a = 1 / 2 → ∀ x ∈ Ico l s, 1 / 2 < g x) ∧
    ∀ x ∈ Ioo l u, ∃ d, HasDerivAt g d x ∧
      v * (1 - 2 * g x) * d = attach - (attach + detach) * g x

/-- **Current balance on a reduced branch.** Every anchored reduced branch on $[l,u]$
with motility $v$ satisfies the steady segment equations at zero spacing with current
$x↦vg(x)(1-g(x))$. -/
theorem IsReducedBranch.steady {attach detach v l u s a : ℝ} {g : ℝ → ℝ}
    (h : IsReducedBranch attach detach v l u s a g) :
    IsSteadyOn attach detach v 0 l u g (fun x => flux v (g x)) := by
  obtain ⟨hlu, hv, hd, ha, _, _, hc, hm, _, hode⟩ := h
  refine ⟨hlu, hv, le_rfl, hd, ha, hc, ?_, hm, ?_⟩
  · exact (continuousOn_const.mul hc).mul (continuousOn_const.sub hc)
  intro x hx
  obtain ⟨d, hg, he⟩ := hode x hx
  refine ⟨⟨d, hg, by simp⟩, ?_⟩
  rw [← he, show v * (1 - 2 * g x) * d = v * d * (1 - g x) + v * g x * -d by ring]
  exact (hg.const_mul v).mul (hg.const_sub 1)

/-- **Maximal current.** At positive motility $v$, the flux at every real density $r$
is at most $v/4$, with equality exactly at $r=1/2$. -/
theorem maximal_current {v : ℝ} (hv : 0 < v) (r : ℝ) :
    flux v r ≤ v / 4 ∧ (flux v r = v / 4 ↔ r = 1 / 2) := by
  have he : v / 4 - flux v r = v * (r - 1 / 2) ^ 2 := by unfold flux; ring
  refine ⟨sub_nonneg.mp (he.symm ▸ mul_nonneg hv.le (sq_nonneg _) : 0 ≤ v / 4 - flux v r), ?_⟩
  rw [eq_comm, ← sub_eq_zero, he, mul_eq_zero, or_iff_right hv.ne', sq_eq_zero_iff, sub_eq_zero]

/-- **Homogeneous shock matching.** Two distinct real densities at the same positive
motility carry equal currents if and only if their sum is one. -/
theorem shock_iff {v p q : ℝ} (hv : 0 < v) (hne : p ≠ q) :
    flux v p = flux v q ↔ p + q = 1 := by
  have he : flux v p - flux v q = v * (p - q) * (1 - (p + q)) := by unfold flux; ring
  rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right (mul_ne_zero hv.ne' (sub_ne_zero.mpr hne)),
    sub_eq_zero, eq_comm]

/-- **Densities at a prescribed current.** For positive motility $v$ and real current
$J≤v/4$, the real densities carrying $J$ are exactly $1/2±√(1/4-J/v)$, with coincident
roots at capacity. -/
theorem flux_eq_iff {v J : ℝ} (hv : 0 < v) (hJ : J ≤ v / 4) (r : ℝ) :
    flux v r = J ↔ r = 1 / 2 + √(1 / 4 - J / v) ∨ r = 1 / 2 - √(1 / 4 - J / v) := by
  have hn : 0 ≤ 1 / 4 - J / v := sub_nonneg.mpr ((div_le_iff₀ hv).mpr (by linarith))
  calc
    flux v r = J ↔ J / v = r * (1 - r) := by
      rw [div_eq_iff hv.ne', show r * (1 - r) * v = flux v r by unfold flux; ring, eq_comm]
    _ ↔ (r - 1 / 2) ^ 2 = √(1 / 4 - J / v) ^ 2 := by
      rw [Real.sq_sqrt hn]; constructor <;> intro h <;> linarith
    _ ↔ _ := by
      rw [sq_eq_sq_iff_eq_or_eq_neg]
      constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-- **Candidate defect traces.** Write $b$ for the right exit branch evaluated at the
interface and $J=v_Rb(1-b)$. The ordered pair gives the left and right densities.
For $J>v_L/4$ it is $(1/2,1/2-√(1/4-(v_L/4)/v_R))$; otherwise it is
$(1/2+√(1/4-J/v_L),b)$. Equality uses the second case. This formula extends to real
inputs by taking division by zero and square roots of negative arguments to be zero. -/
def interfaceTraces (vL vR b : ℝ) : ℝ × ℝ :=
  if vL / 4 < flux vR b then (1 / 2, 1 / 2 - √(1 / 4 - (vL / 4) / vR))
  else (1 / 2 + √(1 / 4 - flux vR b / vL), b)

/-- **Capacity-limited interface.** For positive motilities, if the right exit branch
at density $b$ carries more than $v_L/4$, then $v_R>v_L$. The candidate traces are
half density on the left and strictly between zero and half on the right. Both currents
are $v_L/4$. -/
theorem interface_over_capacity {vL vR b : ℝ} (hl : 0 < vL) (hr : 0 < vR)
    (hj : vL / 4 < flux vR b) :
    let t := interfaceTraces vL vR b
    vL < vR ∧ t.1 = 1 / 2 ∧ t.2 ∈ Ioo 0 (1 / 2) ∧
      flux vL t.1 = vL / 4 ∧ flux vR t.2 = vL / 4 := by
  have h := hj.trans_le (maximal_current hr b).1
  have hp : 0 < 1 / 4 - (vL / 4) / vR := sub_pos.mpr ((div_lt_iff₀ hr).mpr (by linarith))
  have hs : √(1 / 4 - (vL / 4) / vR) < 1 / 2 := by
    nlinarith [Real.sq_sqrt hp.le, div_pos (div_pos hl (by norm_num : (0 : ℝ) < 4)) hr]
  unfold interfaceTraces
  rw [ite_eq_left hj]
  exact ⟨by linarith, rfl, ⟨sub_pos.mpr hs, sub_lt_self _ (Real.sqrt_pos.2 hp)⟩,
    (maximal_current hl _).2.mpr rfl, (flux_eq_iff hr h.le _).mpr (Or.inr rfl)⟩

/-- **Interface retaining the exit branch.** For $v_L>0$ and right current
$J=v_Rb(1-b)≤v_L/4$, the right trace stays at $b$ and the left trace is at least
$1/2$. Both carry $J$. This includes equality at capacity. -/
theorem interface_within_capacity {vL vR b : ℝ} (hl : 0 < vL) (hj : flux vR b ≤ vL / 4) :
    let t := interfaceTraces vL vR b
    1 / 2 ≤ t.1 ∧ t.2 = b ∧ flux vL t.1 = flux vR t.2 := by
  unfold interfaceTraces
  rw [ite_eq_right hj.not_gt]
  exact ⟨le_add_of_nonneg_right (Real.sqrt_nonneg _), rfl,
    (flux_eq_iff hl hj _).mpr (Or.inl rfl)⟩

/-- **Motility drop.** When $0<v_R<v_L$ and the right exit branch has density
$1/2≤b<1$, the candidate left trace is strictly larger than $b$, the right trace is
$b$ and the two currents agree. -/
theorem interface_drop {vL vR b : ℝ} (hr : 0 < vR) (hv : vR < vL) (hb : b ∈ Ico (1 / 2) 1) :
    let t := interfaceTraces vL vR b
    b < t.1 ∧ t.2 = b ∧ flux vL t.1 = flux vR t.2 := by
  have hl := hr.trans hv
  obtain ⟨ha, he, hJ⟩ := interface_within_capacity hl
    ((maximal_current hr b).1.trans (by linarith : vR / 4 ≤ vL / 4))
  refine ⟨?_, he, hJ⟩
  let a := (interfaceTraces vL vR b).1
  have hlt : flux vL a < flux vL b := by
    rw [show flux vL a = flux vR b from hJ.trans (congrArg (flux vR) he)]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hv (by linarith [hb.1]))
      (sub_pos.mpr hb.2)
  have hfac : flux vL b - flux vL a = vL * (a - b) * (a + b - 1) := by unfold flux; ring
  have hn : 0 ≤ a + b - 1 := by change 1 / 2 ≤ a at ha; linarith [hb.1]
  by_contra! h
  exact (sub_pos.mpr hlt).not_ge (hfac.trans_le
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hl.le (sub_nonpos.mpr h)) hn))

end MFALK.MotorDensity
