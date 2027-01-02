/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Sign
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.EdgeTest

/-!
# Testing the edges of an endpoint drawing

Check the exterior edge criterion against every pair of numbered vertices. Combine it
with the test for a local piece, removing the hidden edges of the exterior graph.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

open Internal.RawArith

variable {X : Type} {c : X → Word} {n : X → ℕ} {t : ∀ x, Coeff (n x)}
  {a b u v : ∀ x, Vertex (n x)} {f : ∀ x, Slot (n x) → Bool}

private theorem against (hn : Counts c n) (ht : Params c t) (ha : Indexed c a) (hb : Indexed c b)
    (hu : Indexed c u) (hv : Indexed c v) : Checks c (fun x => Keep none (u x) → Keep none (v x) →
      crossesInt (site (t x) (a x)) (site (t x) (b x)) (site (t x) (u x))
        (site (t x) (v x)) = true →
      Above (t x) (a x) (b x) (u x) (v x)) := by
  have cr := crossing (ha.site hn ht) (hb.site hn ht) (hu.site hn ht) (hv.site hn ht)
  exact (keep hn hu).imp ((keep hn hv).imp (cr.imp (above hn ht ha hb hu hv)))

private theorem every (hn : Counts c n) (p : ∀ x, Vertex (n x) → Prop)
    (h : Checks (push c (count ∘ n)) (fun u => p u.1 ((number _).symm u.2))) :
    Checks c (fun x => ∀ a, p x a) :=
  (allFin hn.size (fun x i => p x ((number _).symm i)) h).congr
    fun _ => (number _).symm.surjective.forall.symm

/-- Test an initial exterior edge using the two bounded loops from `BaseEdge`. -/
theorem baseEdge (hn : Counts c n) (ht : Params c t) (ha : Indexed c a) (hb : Indexed c b) :
    Checks c (fun x => BaseEdge (t x) (a x) (b x)) := by
  unfold BaseEdge
  apply (ha.eq hb).neg.both
  apply (keep hn ha).both
  apply (keep hn hb).both
  let m := count ∘ n
  let s (u : Σ x, Fin (m x)) := m u.1
  apply every hn
  apply every (hn.up m)
  have hi := unrank (X := Σ x, Fin (m x)) (n := fun u => n u.1) (i := fun u => u.2) (index c m)
  have hj := unrank (X := Σ x, Fin (s x)) (n := fun u => n u.1.1) (i := fun u => u.2)
    (index (push c m) s)
  exact against ((hn.up m).up s) ((ht.up m).up s) ((ha.up m).up s) ((hb.up m).up s) (hi.up s) hj

/-- Test a numbered edge of either full drawing given a polynomial bit test. -/
theorem outputEdge (hn : Counts c n) (ht : Params c t) (ha : Indexed c a) (hb : Indexed c b)
    (hf : Bits c f) : Checks c (fun x => OutputEdge (t x) (f x) (a x) (b x)) := by
  have pieces := (localEdge hn ha hb hf).either (localEdge hn hb ha hf)
  exact ((ha.eq hb).neg.both pieces).either ((baseEdge hn ht ha hb).both (hidden hn ha hb).neg)

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code
