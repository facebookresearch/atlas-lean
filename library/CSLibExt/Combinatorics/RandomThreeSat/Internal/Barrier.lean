/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Program
import Mathlib.Tactic.Linarith

/-!
# Backward comparison along a slab
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Occupancy Rates Census Filter Topology

variable {n : ℕ}

/-- The deterministic part of the distributional neighbourhood used for the induction. -/
def Close (x : Census n) (p : Point) (M : ℝ) (K : ℕ) (δ : ℝ) : Prop :=
  x.score (expWeight 2) ≤ M * n ∧ |(x.a : ℝ) - n * p.two| ≤ δ*n ∧
  |(x.b : ℝ) - n * p.three| ≤ δ*n ∧
  ∀ ij ∈ square K, x.score (cell ij.1 ij.2) ≤ n * (p.bound ij.1 ij.2 + δ)

-- The initial counts of a valid frame are close precisely when the frame fits the point.
private theorem fits_iff {F : Frame n} {p : Point} {M δ : ℝ} {K : ℕ} :
    Fits F p 2 M K δ ↔ F.Valid ∧ Close F.counts p M K δ := by
  have ha : (F.counts.a : ℝ) = F.num 2 := F.initial_clauses 2
  have hb : (F.counts.b : ℝ) = F.num 3 := F.initial_clauses 3
  simp only [Fits,Close,Frame.counts_score,ha,hb]

/-- A finite sequence of count comparisons with a prescribed terminal region. -/
def Barrier (s : Slab) (M : ℝ) (K : ℕ) (δ : ℝ) (J : ℕ) (γ ε : ℝ) (n : ℕ) : Prop :=
  ∃ T : ℕ, ∃ f : ℕ → Census n → ℝ,
    (∀ i < T, Propagate (f i) (f (i+1))) ∧
    (∀ x, x.Balanced → x.Quiet → Close x (point s 0) M K δ → f 0 x ≤ ε) ∧
    (∀ x, x.Balanced → x.Quiet → ε / 2 ≤ f T x ∧ (f T x < 1 → Close x (point s 1) M J γ))

/-- Uniform existence of the count comparisons on one slab. -/
def HasBarrier (s : Slab) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ J : ℕ, ∀ γ ε : ℝ, 0 < γ → 0 < ε →
    ∃ K : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Barrier s M K δ J γ ε n

-- A slab barrier propagates safety for the base-two moment from right to left.
theorem safe_of_barrier {s : Slab} (h : HasBarrier s) (he : Safe 2 (point s 1)) :
    Safe 2 (point s 0) := by
  intro M hM ε hε
  obtain ⟨J,γ,hγ,hend⟩ := he M hM (ε/2) (by positivity)
  obtain ⟨K,δ,hδ,hh⟩ := h M hM J γ ε hγ hε
  refine ⟨K,δ,hδ,?_⟩
  filter_upwards [hend,hh] with n hn hb
  obtain ⟨T,f,hstep,hstart,hstop⟩ := hb
  have hT : Upper (f T) := by
    intro F hv
    obtain ⟨hmin,hsmall⟩ := hstop F.counts hv.balanced F.quiet
    rcases le_or_gt 1 (f T F.counts) with hhigh|hlow
    · exact F.failure_mem.2.trans hhigh
    · exact (hn F (fits_iff.mpr ⟨hv,hsmall hlow⟩)).trans hmin
  intro F hF
  obtain ⟨hv,hc⟩ := fits_iff.mp hF
  exact (propagate_many T f hstep hT F hv).trans (hstart _ hv.balanced F.quiet hc)

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
