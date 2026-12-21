/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Finite endpoint tests for a union of closed intervals

Checking that every endpoint belongs to some closed interval is not sufficient: there
can be an open gap between two covered endpoints. Instead test whether an interval
continues to the right of each breakpoint before the right boundary. Finiteness allows
these tests on rational breakpoints to certify coverage of all real points.
-/

public section
namespace FiniteIntervalCover
open Finset

/-- **Right-neighborhood coverage at the breakpoints.** An interval must contain the
probe at its left-inclusive, right-exclusive test; a singleton therefore never covers a
right neighborhood. The right end of the observation window is not itself tested.

Source: finite breakpoint criterion for interval unions, defined here. -/
@[expose] def Pass (a b : ℚ) (E : Finset ℚ) (P : Finset (ℚ × ℚ)) :=
  ∀ x ∈ E, a ≤ x → x < b → ∃ q ∈ P, q.1 ≤ x ∧ x < q.2

/-- **Closed intervals cover the half-open real window `[a,b)` iff every probe passes.**
Use any finite rational grid containing both window ends and both endpoints of every
interval. In the reverse direction, the greatest grid point not exceeding a real query
supplies a witness covering the query itself. In the forward direction, apply coverage
strictly between a probe and its next grid point, so a mere endpoint contact cannot
conceal a positive-length gap.

Source: finite-order and density argument proved here. -/
theorem closed_iff_probes (a b : ℚ) (E : Finset ℚ) (P : Finset (ℚ × ℚ)) (left : a ∈ E)
    (right : b ∈ E) (bounds : ∀ q ∈ P, q.1 ∈ E ∧ q.2 ∈ E) :
    (∀ x : ℝ, (a : ℝ) ≤ x → x < (b : ℝ) → ∃ q ∈ P, (q.1 : ℝ) ≤ x ∧ x ≤ (q.2 : ℝ)) ↔
      Pass a b E P := by
  classical
  constructor
  · intro cover u hu au ub
    let F := E.filter (u < ·); have bF : b ∈ F := mem_filter.mpr ⟨right,ub⟩
    let v := F.min' ⟨b,bF⟩; have hv := mem_filter.mp (F.min'_mem ⟨b,bF⟩)
    have uv : u < v := hv.2; have vb : v ≤ b := min'_le F _ bF
    let mid : ℚ := (u+v)/2
    have um : u < mid := by dsimp [mid]; linarith
    have mv : mid < v := by dsimp [mid]; linarith
    obtain ⟨q,m,lo,hi⟩ := cover (mid : ℝ) (by exact_mod_cast au.trans um.le)
      (by exact_mod_cast mv.trans_le vb)
    have lo' : q.1 ≤ mid := by exact_mod_cast lo
    have hi' : mid ≤ q.2 := by exact_mod_cast hi
    refine ⟨q,m,?_,um.trans_le hi'⟩; by_contra! bad
    have minimal : v ≤ q.1 := min'_le F _ (mem_filter.mpr ⟨(bounds _ m).1,bad⟩)
    exact (mv.trans_le minimal).not_ge lo'
  · intro test x ax xb
    let F := E.filter (fun u : ℚ => (u : ℝ) ≤ x); have aF : a ∈ F := mem_filter.mpr ⟨left,ax⟩
    let u := F.max' ⟨a,aF⟩; have hu := mem_filter.mp (F.max'_mem ⟨a,aF⟩)
    have ux : (u : ℝ) ≤ x := hu.2
    have ub : u < b := by exact_mod_cast ux.trans_lt xb
    obtain ⟨q,m,lo,hi⟩ := test u hu.1 (le_max' F _ aF) ub
    refine ⟨q,m,(show (q.1 : ℝ) ≤ u by exact_mod_cast lo).trans ux,?_⟩
    by_contra! tooShort
    have maximum : q.2 ≤ u := le_max' F _ (mem_filter.mpr ⟨(bounds _ m).2,tooShort.le⟩)
    exact hi.not_ge maximum


/-- **One open elementary cell has constant coverage.** Between consecutive grid points,
a closed interval with grid endpoints contains an interior real point exactly when it
passes the half-open test at the cell's left boundary. This justifies returning the
whole open cell as a certificate of failure rather than merely a missing test flag.

Source: endpoint order argument proved here. -/
theorem closed_on_cell {E : Finset ℚ} {u v a b : ℚ} (aE : a ∈ E) (bE : b ∈ E)
    (empty : ∀ q ∈ E, u < q → v ≤ q) {x : ℝ} (ux : (u : ℝ) < x) (xv : x < (v : ℝ)) :
    ((a : ℝ) ≤ x ∧ x ≤ (b : ℝ)) ↔ a ≤ u ∧ u < b := by
  constructor
  · rintro ⟨lo,hi⟩; constructor
    · by_contra! bad; have cross : (v : ℝ) ≤ a := by exact_mod_cast empty a aE bad
      exact (xv.trans_le cross).not_ge lo
    · exact_mod_cast ux.trans_le hi
  · rintro ⟨lo,hi⟩; have before : (a : ℝ) ≤ u := by exact_mod_cast lo
    have after : (v : ℝ) ≤ b := by exact_mod_cast empty b bE hi
    exact ⟨before.trans ux.le,xv.le.trans after⟩

end FiniteIntervalCover
