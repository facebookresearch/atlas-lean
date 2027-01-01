/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.PolySite
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Det

/-!
# Checking a comparison of two chords in polynomial time

The crossing test and all four cleared height comparisons use signed arithmetic
without division. The last three comparisons share the same function of the ordinal,
with exponents one, two and three.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

open Internal.RawArith

variable {X : Type} {c : X → Word} {n : X → ℕ} {t : ∀ x, Coeff (n x)}
  {a b u v : ∀ x, Vertex (n x)}

private theorem opposite {f g : X → ℤ} (h : Signed c f) (k : Signed c g) :
    Checks c (fun x => (0 < f x ∧ g x < 0) ∨ (f x < 0 ∧ 0 < g x)) := by
  have z := int c 0
  exact ((z.lt h).both (k.lt z)).either ((h.lt z).both (z.lt k))

/-- Test proper crossing of two chords given their four integer endpoints. -/
theorem crossing {p q r s : X → ℤ × ℤ} (hp : XY c p) (hq : XY c q) (hr : XY c r) (hs : XY c s) :
    Checks c (fun x => crossesInt (p x) (q x) (r x) (s x) = true) := by
  simp only [crossesInt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  exact (opposite (hr.area hs hp) (hr.area hs hq)).both (opposite (hp.area hq hr) (hp.area hq hs))

private theorem leadingTest {f g h k : X → ℤ} (hf : Signed c f) (hg : Signed c g)
    (hh : Signed c h) (hk : Signed c k) : Checks c (fun x => leading (f x) (g x) (h x) (k x)) := by
  have z := int c 0
  have tail := (z.lt hh).either ((hh.eq z).both (z.lt hk))
  have rest := (z.lt hg).either ((hg.eq z).both tail)
  exact (z.lt hf).either ((hf.eq z).both rest)

private theorem evaluate {z : ∀ x, Vertex (n x) → ℤ}
    (ha : XY c (fun x => site (t x) (a x))) (hb : XY c (fun x => site (t x) (b x)))
    (hu : XY c (fun x => site (t x) (u x))) (hv : XY c (fun x => site (t x) (v x)))
    (fa : Signed c (fun x => z x (a x))) (fb : Signed c (fun x => z x (b x)))
    (fu : Signed c (fun x => z x (u x))) (fv : Signed c (fun x => z x (v x))) :
    Signed c (fun x => testZ (t x) (z x) (a x) (b x) (u x) (v x)) := by
  have o := ha.area hb hu
  have s := (((hb.area hu hv).mul fa).add ((hu.area ha hv).mul fb)).add ((ha.area hb hv).mul fu)
  exact o.mul ((o.mul fv).sub s)

/-- Check the lexicographic height test on indexed vertices for available coefficients. -/
theorem above (hn : Counts c n) (ht : Params c t) (ha : Indexed c a) (hb : Indexed c b)
    (hu : Indexed c u) (hv : Indexed c v) :
    Checks c (fun x => Above (t x) (a x) (b x) (u x) (v x)) := by
  have pa := ha.site hn ht
  have pb := hb.site hn ht
  have pu := hu.site hn ht
  have pv := hv.site hn ht
  have h := evaluate (z := fun x => floorZ (t x)) pa pb pu pv (ha.floor hn ht) (hb.floor hn ht)
    (hu.floor hn ht) (hv.floor hn ht)
  let f (x) (i : Vertex (n x)) : ℤ := (number _ i).val
  have h₁ := evaluate (z := f) pa pb pu pv (Counts.int ha) (Counts.int hb)
    (Counts.int hu) (Counts.int hv)
  have hp (k : ℕ) := evaluate (z := fun x i => f x i ^ k) pa pb pu pv
    ((Counts.int ha).pow k) ((Counts.int hb).pow k) ((Counts.int hu).pow k) ((Counts.int hv).pow k)
  exact leadingTest h h₁ (hp 2) (hp 3)

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code
