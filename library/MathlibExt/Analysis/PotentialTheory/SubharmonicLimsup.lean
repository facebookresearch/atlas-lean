/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Semicontinuity.Defs
public import MathlibExt.Analysis.PDE.HarmonicDecay
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MathlibExt.Analysis.PDE.LaplaceMeanValue
import MathlibExt.Analysis.PDE.SphericalShellProfile

/-!
# Punctured upper limits of planar subharmonic functions

Subharmonicity on an open subset of the plane is expressed by upper semicontinuity and
comparison with harmonic functions on discs. The value `⊥` represents negative infinity.
-/

public section

open Filter Metric Set
open scoped Topology
open MathlibExt.Analysis.AMR22Problem3027Wanted (IsHarmonicOn)
open MathlibExt.Analysis.PDE.LaplaceMeanValueWanted (harmonicOnNhd_iff_forall_average_closedBall)

namespace Complex

/-- Let $U$ be open in the complex plane and $u : U \to \mathbb R \cup \{-\infty\}$ subharmonic:
$u$ is upper semicontinuous on $U$ and satisfies harmonic comparison. That is, on each closed disc
of positive radius contained in $U$, every real function continuous on the disc and harmonic in its
interior that majorizes $u$ on the boundary also majorizes it in the interior. Harmonicity is
expressed in real and imaginary coordinates. Then at each $p \in U$, the value $u(p)$ equals
the limit superior of $u(z)$ as $z$ tends to $p$ through $U \setminus \{p\}$.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§7.4.1,
Definition 7.4.1, pp. 187–188, and Proposition 7.4.4, p. 190)
(not read; unverified)][lebl2026gcca]. -/
theorem eq_punctured_limsup_of_subharmonicOn {U : Set ℂ} (hU : IsOpen U)
    {u : ℂ → WithBot ℝ} (hu : UpperSemicontinuousOn u U)
    (hcomp : ∀ (c : ℂ) (r : ℝ), 0 < r → closedBall c r ⊆ U → ∀ h : ℂ → ℝ,
      IsHarmonicOn (ball (orthonormalBasisOneI.repr c) r) (h ∘ orthonormalBasisOneI.repr.symm) →
      ContinuousOn h (closedBall c r) → (∀ z ∈ sphere c r, u z ≤ h z) →
      ∀ z ∈ ball c r, u z ≤ h z)
    {p : ℂ} (hp : p ∈ U) : u p = limsup u (𝓝[U \ {p}] p) := by
  have hupper : UpperSemicontinuousWithinAt u (U \ {p}) p := (hu p hp).mono sdiff_subset
  obtain ⟨b, hb⟩ := exists_gt (u p)
  have hbdd : (𝓝[U \ {p}] p).IsBoundedUnder (· ≤ ·) u :=
    ⟨b, (hupper b hb).mono fun _ h ↦ h.le⟩
  refine le_antisymm ?_ ((limsup_le_iff (h₂ := hbdd)).2 hupper)
  by_contra! hlt
  obtain ⟨a, ha, hap⟩ := WithBot.lt_iff_exists_coe_btwn.mp hlt
  have he := eventually_nhdsWithin_iff.mp (eventually_lt_of_limsup_lt ha hbdd)
  have hp' : p ∈ interior U := by rwa [hU.interior_eq]
  obtain ⟨r, hr, hdisc⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hp')).and he)
  have hh : InnerProductSpace.HarmonicOnNhd (fun _ ↦ a) (ball (orthonormalBasisOneI.repr p) r) := by
    refine (harmonicOnNhd_iff_forall_average_closedBall isOpen_ball contDiffOn_const).2 ?_
    intro x s hs _
    exact MeasureTheory.setAverage_const (measure_closedBall_pos _ x hs).ne'
      MeasureTheory.measure_closedBall_lt_top.ne a
  apply hap.not_ge
  refine hcomp p r hr (fun _ hz ↦ (hdisc hz).1) (fun _ ↦ a) hh.isHarmonicOn continuousOn_const
    ?_ p (mem_ball_self hr)
  intro z hz
  obtain ⟨hzU, hzlt⟩ := hdisc (sphere_subset_closedBall hz)
  exact (hzlt ⟨hzU, ne_of_mem_sphere hz hr.ne'⟩).le

end Complex
