/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.RectangleEdgeDirichletData
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Tests for `MathlibExt.Analysis.PDE.RectangleEdgeDirichlet`.

* For every bottom datum `f`, the function equal to `f(x)` at the points `(x, 0)` of the bottom
  open edge and to `0` elsewhere solves the one-edge problem: the values on an edge need not be
  limits of interior values.
* The zero function is harmonic on the rectangle but does not solve the one-edge problem with the
  datum `1`, so the edge condition matters.
* The function equal to `1` at the centre of the rectangle and to `0` elsewhere agrees with the zero
  datum on all four open edges but is not harmonic, so the harmonic condition matters.
* The corner `(0, 0)` lies in the closed rectangle but in no open edge. -/

open Filter Topology MathlibExt.Analysis.PDE.RectangleEdgeDirichlet
open MathlibExt.Analysis.AMR22Problem3027Wanted (IsHarmonicOn)

namespace MathlibExtTest.Analysis.PDE.RectangleEdgeDirichletData

-- The values on an edge need not be limits of interior values.
open Classical in
example {a b : ℝ} (hb : 0 < b) (f : ℝ → ℝ) :
    IsOneEdgeDirichletSolution a b f
      (fun p => if p ∈ bottomEdge a then f (p 0) else 0) := by
  have hopen : IsOpen (openRectangle a b) := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0 := by fun_prop
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 1 := by fun_prop
    exact (isOpen_lt continuous_const h0).inter ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))
  -- A function that vanishes on the open rectangle is harmonic there.
  have hharm (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hu : ∀ p ∈ openRectangle a b, u p = 0) :
      IsHarmonicOn (openRectangle a b) u := by
    refine ⟨(contDiffOn_const (c := (0 : ℝ))).congr hu, fun x hx => ?_⟩
    have h : u =ᶠ[𝓝 x] fun _ => (0 : ℝ) := eventually_of_mem (hopen.mem_nhds hx) hu
    rw [(h.iteratedFDeriv ℝ 2).eq_of_nhds, iteratedFDeriv_const_of_ne (by norm_num)]
    simp
  refine ⟨hharm _ fun p hp => ite_eq_right fun h => ?_,
    fun p hp => ite_eq_left hp, fun p hp => ite_eq_right fun h => ?_,
    fun p hp => ite_eq_right fun h => ?_, fun p hp => ite_eq_right fun h => ?_⟩
  · exact absurd h.2.2 hp.2.2.1.ne'
  · have h1 : p 1 = 0 := h.2.2
    have h2 : p 1 = b := hp.2.2
    linarith
  · exact absurd hp.1 h.1.ne'
  · exact absurd h.2.2 hp.2.1.ne'

-- The edge condition matters: zero is harmonic but misses the datum `1` on the bottom edge.
example {a b : ℝ} (ha : 0 < a) : IsHarmonicOn (openRectangle a b) (fun _ => (0 : ℝ)) ∧
    ¬ IsOneEdgeDirichletSolution a b (fun _ => 1) (fun _ => 0) := by
  have hopen : IsOpen (openRectangle a b) := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0 := by fun_prop
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 1 := by fun_prop
    exact (isOpen_lt continuous_const h0).inter ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))
  -- A function that vanishes on the open rectangle is harmonic there.
  have hharm (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hu : ∀ p ∈ openRectangle a b, u p = 0) :
      IsHarmonicOn (openRectangle a b) u := by
    refine ⟨(contDiffOn_const (c := (0 : ℝ))).congr hu, fun x hx => ?_⟩
    have h : u =ᶠ[𝓝 x] fun _ => (0 : ℝ) := eventually_of_mem (hopen.mem_nhds hx) hu
    rw [(h.iteratedFDeriv ℝ 2).eq_of_nhds, iteratedFDeriv_const_of_ne (by norm_num)]
    simp
  refine ⟨hharm _ fun _ _ => rfl, fun h => ?_⟩
  have := h.2.1 !₂[a / 2, 0] ⟨by simp; linarith, by simp; linarith, by simp⟩
  norm_num at this

-- The harmonic condition matters: a jump at the centre agrees with zero data on all four edges.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ IsEdgeDirichletSolution a b 0 0 0 0
      (fun p => if p = !₂[a / 2, b / 2] then 1 else 0) := by
  have hopen : IsOpen (openRectangle a b) := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0 := by fun_prop
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 1 := by fun_prop
    exact (isOpen_lt continuous_const h0).inter ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))
  set c : EuclideanSpace ℝ (Fin 2) := !₂[a / 2, b / 2] with hcdef
  intro h
  have hc : c ∈ openRectangle a b := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hcdef] <;> linarith
  have hcont : ContinuousAt (fun p => if p = c then (1 : ℝ) else 0) c :=
    (h.1.1.continuousOn).continuousAt (hopen.mem_nhds hc)
  have h1 : Tendsto (fun p => if p = c then (1 : ℝ) else 0) (𝓝[≠] c) (𝓝 1) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun p => if p = c then (1 : ℝ) else 0) (𝓝[≠] c) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun p hp => (ite_eq_right hp).symm)
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

-- No corner belongs to an open edge or to the open rectangle: here the corner `(0, 0)`.
example (a b : ℝ) : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ∉
    bottomEdge a ∪ topEdge a b ∪ leftEdge b ∪ rightEdge a b ∪ openRectangle a b := by
  simp [bottomEdge, topEdge, leftEdge, rightEdge, openRectangle]

end MathlibExtTest.Analysis.PDE.RectangleEdgeDirichletData
