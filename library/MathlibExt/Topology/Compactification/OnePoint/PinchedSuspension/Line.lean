/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OnePoint.PinchedSuspension.Strip
public import MathlibExt.Topology.Convenient.QuotientProduct
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Tactic

/-!
# Strong deformation onto the compactified midline of the strip
-/

public noncomputable section
open Set Topology OnePoint Filter
open scoped unitInterval
open MathlibExt.Topology.ConwayKnotShared.KnotTheory (disk2)
namespace PinchedSuspension

private def frame (z : I × I) : OnePoint strip := stripHomeomorph ⟦chord z⟧
private lemma frame_quot : IsQuotientMap frame :=
  stripHomeomorph.isQuotientMap.comp (isQuotientMap_quotient_mk'.comp chord_presentation.1)
private lemma frame_finite (x : I) (t : Ioo (0 : ℝ) 1) : frame (x,time t) =
    OnePoint.some (stripPoint x (realHeight.symm t)) := by
  simpa [frame] using strip_finite x (realHeight.symm t)
private lemma frame_end (x t : I) (h : t = 0 ∨ t = 1) : frame (x,t) = ∞ := by
  rcases h with rfl | rfl
  · exact (congrArg (fun z : disk2 => stripHomeomorph (Quotient.mk _ z)) (chord_bottom x)).trans
      strip_infty.1
  · exact (congrArg (fun z : disk2 => stripHomeomorph (Quotient.mk _ z)) (chord_top x)).trans
      strip_infty.2

private def push (c t : I) : OnePoint strip → OnePoint strip :=
  OnePoint.map fun p => stripPoint (Icc.convexComb (stripProd p).1 c t) (stripProd p).2
private lemma push_frame (c t u h : I) :
    push c t (frame (u,h)) = frame (Icc.convexComb u c t,h) := by
  by_cases hb : h = 0 ∨ h = 1
  · rw [frame_end _ _ hb, frame_end _ _ hb]; rfl
  · have hh : (u,h) ∈ inside I := by by_contra hn; exact hb ((outside I _).mp hn)
    let s : Ioo (0 : ℝ) 1 := ⟨h.val,hh⟩
    change push c t (frame (u,time s)) = frame (_,time s)
    rw [frame_finite, frame_finite]; rfl

private lemma push_cont (c : I) : Continuous (fun p : I × OnePoint strip => push c p.1 p.2) := by
  apply (frame_quot.prodMap_right (K := I)).continuous_iff.mpr
  change Continuous fun z : I × (I × I) => push c z.1 (frame z.2)
  simp_rw [show ∀ z : I × (I × I), push c z.1 (frame z.2) =
    frame (Icc.convexComb z.2.1 c z.1,z.2.2) from fun _ => push_frame ..]
  apply frame_quot.continuous.comp
  apply Continuous.prodMk _ continuous_snd.snd
  apply Continuous.subtype_mk; change Continuous fun z : I × (I × I) =>
    (1 - z.1.val) * z.2.1.val + z.1.val * c.val
  fun_prop

-- An actual copy of the compactified vertical line, including the shared point at infinity.
def line (c : I) : OnePoint ℝ → OnePoint strip := OnePoint.map (stripPoint c)
lemma line_embedding (c : I) : IsClosedEmbedding (line c) := by
  have : LocallyCompactSpace strip := stripProd.isOpenEmbedding.locallyCompactSpace
  have hp : IsProperMap (stripPoint c) := stripProd.symm.isProperMap.comp
    (((isProperMap_const (X := PUnit.{1}) c).prodMap (isProperMap_id (X := ℝ))).comp
      (Homeomorph.punitProd ℝ).symm.isProperMap)
  have h : Continuous (line c) := OnePoint.continuous_map hp.continuous (by
    rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp hp).2)
  apply h.isClosedEmbedding
  intro x y e; induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · rfl
  · exact (OnePoint.infty_ne_coe _ e).elim
  · exact (OnePoint.coe_ne_infty _ e).elim
  · exact congrArg OnePoint.some (congrArg (fun p : strip => p.val.2) (OnePoint.coe_eq_coe.mp e))

def lineProjection (c : I) : C(OnePoint strip, OnePoint strip) :=
  ⟨push c 1, (push_cont c).comp (continuous_const.prodMk continuous_id)⟩

def lineDeformation (c : I) :
    (ContinuousMap.id _).HomotopyRel (lineProjection c) (range (line c)) := by
  refine { toFun := fun p => push c p.1 p.2, continuous_toFun := push_cont c,
           map_zero_left := ?_, map_one_left := fun _ => rfl, prop' := ?_ }
  · intro x; induction x using OnePoint.rec with
    | infty => rfl
    | coe p => change OnePoint.some (stripPoint (Icc.convexComb _ c 0) _) = ↑p
               rw [Icc.convexComb_zero]; rfl
  · intro t x hx; obtain ⟨y,rfl⟩ := hx; induction y using OnePoint.rec with
    | infty => rfl
    | coe y => change OnePoint.some (stripPoint (Icc.convexComb c c t) y) = _
               rw [Icc.convexComb_eq]; rfl

lemma deformation_finite (c t u : I) (y : ℝ) :
    lineDeformation c (t, OnePoint.some (stripPoint u y)) =
      OnePoint.some (stripPoint (Icc.convexComb u c t) y) := by rfl
lemma deformation_infty (c t : I) : lineDeformation c (t, ∞) = ∞ := by rfl

/-- **The compactified strip strongly deformation retracts onto each compactified vertical line.**
For any $0\le c\le1$, the identity of the compactified strip is homotopic to a map onto the
compactified line $x=c$, relative to that line, including infinity. On finite points the
terminal map sends $(u,y)$ to $(c,y)$.

Source: Derived here for the strip compactification posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.5x(3), printed p. 102. -/
theorem line_retract (c : I) : ∃ f : C(OnePoint strip, OnePoint strip),
    Nonempty ((ContinuousMap.id _).HomotopyRel f (range (line c))) ∧
    range f = range (line c) ∧ ∀ u y, f (stripPoint u y) = line c y := by
  refine ⟨lineProjection c, ⟨lineDeformation c⟩, ?_, ?_⟩
  · ext x; constructor
    · rintro ⟨y,rfl⟩; induction y using OnePoint.rec with
      | infty => exact ⟨∞,rfl⟩
      | coe p =>
        refine ⟨↑p.val.2, ?_⟩; change _ = OnePoint.some (stripPoint (Icc.convexComb _ c 1) _)
        rw [Icc.convexComb_one]; rfl
    · rintro ⟨y,rfl⟩; refine ⟨line c y,?_⟩; induction y using OnePoint.rec with
      | infty => rfl
      | coe y => change OnePoint.some (stripPoint (Icc.convexComb c c 1) y) = _
                 rw [Icc.convexComb_one]; rfl
  · intro u y; change OnePoint.some (stripPoint (Icc.convexComb u c 1) y) = _
    rw [Icc.convexComb_one]; rfl

end PinchedSuspension
