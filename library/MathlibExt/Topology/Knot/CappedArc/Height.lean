/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.Caps
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-!
# Continuity and convex containment of the arcs

The two arcs at a good pair are continuous on the closed interval. Any
convex set containing the chord endpoints and the two exits contains the
entire closing path.
-/

@[expose] public noncomputable section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff RealInnerProductSpace
open AffineMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X}
  {F : X → ℝ → R3} {p : X} {I : Set ℝ} {t : ℝ} {L : R3 →L[ℝ] ℝ}

/-- If `F` rises along `L` at `(p, t)` within `S × I` and `p ∈ S`, the constant family with
value `F p` rises along `L` at `(q, t)` within `T × I` for any index set `T` and point `q` in
its ambient space. -/
theorem Rising.fixed (h : Rising S F p I t L) (hp : p ∈ S) (T : Set Y) (q : Y) :
    Rising T (fun _ => F p) q I t L := by
  refine ⟨h.cont.comp (f := fun z : Y × ℝ => (p, z.2)) (x := (q, t))
    (continuousWithinAt_const.prodMk continuousWithinAt_snd) (fun _ hz => ⟨hp, hz.2⟩), ?_⟩
  obtain ⟨U, hu, he⟩ := h.inc
  exact ⟨U, hu, Eventually.of_forall fun _ => mem_of_mem_nhdsWithin hp he⟩

/-- If `F` rises along `L` at `(p, t)` within `S × I` and `p ∈ S`, then `F p` is continuous at
`t` within `I`. -/
theorem Rising.continuousWithinAt (h : Rising S F p I t L) (hp : p ∈ S) :
    ContinuousWithinAt (F p) I t :=
  h.cont.comp (f := fun x => (p, x)) (x := t)
    (continuousWithinAt_const.prodMk continuousWithinAt_id) (fun _ hx => ⟨hp, hx⟩)

/-- If `F` is jointly continuous at `(p, t)` within `S × I` and `L ∘ F q` is strictly increasing
on `I` for each `q ∈ S`, then `F` rises along `L` there. -/
theorem Rising.of_strictMono (hc : ContinuousWithinAt (Function.uncurry F) (S ×ˢ I) (p, t))
    (hm : ∀ q ∈ S, StrictMonoOn (L ∘ F q) I) : Rising S F p I t L :=
  ⟨hc, univ, univ_mem, by
    rw [inter_univ]
    exact eventually_mem_nhdsWithin.mono hm⟩

namespace Scales

variable {f : ℝ → R3} {s : Scales f} {q : ℝ × ℝ}

/-- For a good pair `q` at scales `s`, the closing path is continuous on `[0, 1]`. -/
theorem closing_cont (h : q ∈ s.pairs) : ContinuousOn (s.closing q) (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx₀
  · obtain ⟨_, _, hv⟩ := s.family.ends q h 0 (Or.inl rfl)
    exact hv.continuousWithinAt h
  rcases hx.2.eq_or_lt with rfl | hx₁
  · obtain ⟨_, _, hv⟩ := s.family.ends q h 1 (Or.inr rfl)
    exact hv.continuousWithinAt h
  obtain ⟨_, hv⟩ := s.family.second q h x ⟨hx₀, hx₁⟩
  exact hv.continuousWithinAt h

/-- The retained path is continuous by `AffineMap.lineMap_continuous`
and continuity of the smooth loop. -/
theorem arc_cont (s : Scales f) (q) : Continuous (s.arc q) :=
  s.loop.smooth.continuous.comp lineMap_continuous

/-- For a good pair `q` at scales `s`, suppose a convex set `K` contains `f q.1`, `f q.2`, and
the points at the forward exit from `q.1` and backward exit from `q.2`. Then `s.closing q x`
lies in `K` for every `0 ≤ x ≤ 1`. -/
theorem closing_mem {K : Set R3} (hk : Convex ℝ K) (h : q ∈ s.pairs)
    (ha : f q.1 ∈ K) (hb : f q.2 ∈ K) (h₁ : f (s.forward q.1) ∈ K)
    (h₂ : f (s.backward q.2) ∈ K) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    s.closing q x ∈ K := by
  have g : s.Good q.1 q.2 := h
  have hl := hk.segment_subset ha hb (s.tip_mem g.separated)
  have hr := hk.segment_subset hb ha (s.tip_mem g.gap_rev)
  unfold closing
  rcases le_or_gt x (1 / 3) with h | h
  · rw [poly.left _ _ _ _ h]
    exact hk.lineMap_mem h₁ hl (by constructor <;> linarith [hx.1])
  rcases le_or_gt x (2 / 3) with e | e
  · rw [poly.middle _ _ _ _ ⟨h.le, e⟩]
    exact hk.lineMap_mem hl hr (by constructor <;> linarith)
  · rw [poly.right _ _ _ _ e.le]
    exact hk.lineMap_mem hr h₂ (by constructor <;> linarith [hx.2])

end Scales

end MathlibExt.Topology.Knot.CappedArc
