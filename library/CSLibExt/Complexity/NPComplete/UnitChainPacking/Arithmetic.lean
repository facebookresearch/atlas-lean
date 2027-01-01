/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Graph
public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Color
import CSLibExt.Complexity.NPComplete.HPFolding.Items

/-!
# Polynomial counts for the guard construction

All numerical parameters used to generate the schedule are computable in unary
from unary counts, including the threshold and both weight formulas.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open Cslib.Complexity.PolynomialEncoding FrameLoop
open PolyCount (const)

variable {p b w a k n m : List Bool → ℕ}

/-- The mixed-radix bin value is a polynomial count when its dimension and all
five digits are polynomial counts. This is the bit string case of
`HPFolding.Strips.unaryVal` expressed using `PolyCount`. -/
theorem poly_binVal {q x y z u v : List Bool → ℕ}
    (hq : PolyCount q) (hx : PolyCount x) (hy : PolyCount y) (hz : PolyCount z)
    (hu : PolyCount u) (hv : PolyCount v) :
    PolyCount (fun s => binVal (q s) (x s) (y s) (z s) (u s) (v s)) := by
  have unary {f : List Bool → ℕ} (hf : PolyCount f) : HPFolding.Strips.Unary f := by
    simpa only [List.length_replicate] using HPFolding.Strips.Unary.length (PolyRaw.of_bits hf)
  have h := HPFolding.Strips.unaryVal (unary hq) (unary hx) (unary hy) (unary hz)
    (unary hu) (unary hv)
  simpa only [HPFolding.Strips.ones, List.length_replicate] using
    PolyCount.length (PolyRaw.isPolyTime h)

/-- The number of cuts is a polynomial count from unary vertex and edge counts. -/
theorem poly_cuts (hn : PolyCount n) (hm : PolyCount m) :
    PolyCount (fun s => cuts (n s) (m s)) :=
  ((((const 9).mul hn).add (const 3)).mul hm).sub (const 1)

/-- The unscaled quota is a polynomial count from unary vertex and edge counts. -/
theorem poly_quota (hn : PolyCount n) (hm : PolyCount m) :
    PolyCount (fun s => quota (n s) (m s)) := by
  have hq := (((const 4).mul hn).add (const 1)).mul hm
  have hd := hq.sub (const 1)
  exact poly_binVal hq (const 85) hd hd hd (const 5)

private theorem poly_scale (hp : PolyCount p) : PolyCount (fun s => scale (p s)) :=
  ((const 2).mul hp).add (const 3)

private theorem poly_radix (hp : PolyCount p) : PolyCount (fun s => radix (p s)) :=
  ((const 4).mul (hp.add (const 1))).add (const 1)

/-- The scaled item size is a polynomial count given the cut count and item value in unary. -/
theorem poly_size (hp : PolyCount p) (ha : PolyCount a) :
    PolyCount (fun s => size (p s) (a s)) :=
  (poly_scale hp).mul (((poly_radix hp).mul ha).add (const 1))

/-- The target length is a polynomial count given the cut count and quota in unary. -/
theorem poly_target (hp : PolyCount p) (hb : PolyCount b) :
    PolyCount (fun s => target (p s) (b s)) :=
  (poly_scale hp).mul (((poly_radix hp).mul hb).add (const 4))

/-- The guard length is a polynomial count from the number of cuts and bin length in unary. -/
theorem poly_guardSize (hp : PolyCount p) (hb : PolyCount b) :
    PolyCount (fun s => guardSize (p s) (b s)) :=
  ((hp.add (const 1)).mul (hb.sub (const 2))).add (const 2)

private theorem poly_prize (hp : PolyCount p) (hk : PolyCount k) :
    PolyCount (fun s => prize (p s) (k s)) :=
  ((hp.add (const 1)).pow 3).add ((hk.add (const 1)).pow 2)

private theorem poly_budget (hp : PolyCount p) :
    PolyCount (fun s => budget (p s) (p s)) :=
  PolyCount.sum (f := fun s => prize (p s)) hp
    (poly_prize (hp.precomp polyAfterFrame) (PolyCount.length polyFirstFrame))

private theorem poly_penalty (hp : PolyCount p) :
    PolyCount (fun s => penalty (p s)) :=
  (hp.mul (poly_prize hp hp)).add (const 1)

private theorem poly_full (hp : PolyCount p) (hb : PolyCount b) :
    PolyCount (fun s => fullCost 2 (horizon (p s) (b s))) :=
  (const 2).mul (PolyCount.sum (f := fun _ i => i + 1) ((poly_guardSize hp hb).add hp)
    ((PolyCount.length polyFirstFrame).add (const 1)))

private theorem poly_spans (hp : PolyCount p) (hb : PolyCount b) :
    PolyCount (fun s => spanTotal (p s) (b s)) :=
  ((hp.add (const 1)).mul hb).sub ((const 4).mul (hp.add (const 1)))

/-- The two-place baseline is a polynomial count from unary cuts and bin size. -/
theorem poly_base (hp : PolyCount p) (hb : PolyCount b) :
    PolyCount (fun s => base (p s) (b s)) := by
  have hd := (poly_penalty hp).add ((const 2).mul (poly_budget hp))
  exact ((hd.mul ((poly_full hp hb).add (const 1))).add
    ((poly_penalty hp).mul (poly_spans hp hb))).add (const 1)

/-- The two-place slot limit is a polynomial count from unary cuts and bin size. -/
theorem poly_limit (hp : PolyCount p) (hb : PolyCount b) :
    PolyCount (fun s => limit (p s) (b s)) :=
  (((poly_base hp hb).mul (poly_full hp hb)).add
    ((poly_penalty hp).mul (poly_spans hp hb))).sub ((const 2).mul (poly_budget hp))

/-- Guard weights are polynomial counts from the unary cut count, bin size,
baseline and job index. -/
theorem poly_guardWeight (hp : PolyCount p) (hb : PolyCount b)
    (hw : PolyCount w) (hk : PolyCount k) :
    PolyCount (fun s => guardWeight (p s) (b s) (w s) (k s)) := by
  have hi := PolyCount.length polyFirstFrame
  have hm := (hi.add (const 1)).mul ((hb.precomp polyAfterFrame).sub (const 2))
  have hr := poly_prize (hp.precomp polyAfterFrame) hi
  have h₀ := PolyCount.sum (f := fun s i =>
    if mark (b s) i = k s then prize (p s) i else 0) hp
    (PolyCount.branch (hm.eq (hk.precomp polyAfterFrame)) hr (const 0))
  have h₁ := PolyCount.sum (f := fun s i =>
    if mark (b s) i + 1 = k s then prize (p s) i else 0) hp
    (PolyCount.branch ((hm.add (const 1)).eq (hk.precomp polyAfterFrame)) hr (const 0))
  exact (hw.add h₀).sub h₁

/-- Item weights are polynomial counts from the unary cut count, baseline,
chain length and job index. -/
theorem poly_itemWeight (hp : PolyCount p) (hw : PolyCount w)
    (ha : PolyCount a) (hk : PolyCount k) :
    PolyCount (fun s => itemWeight (p s) (w s) (a s) (k s)) := by
  have h := poly_penalty hp
  exact (hw.add (PolyCount.branch ((hk.add (const 1)).eq ha) h (const 0))).sub
    (PolyCount.branch (hk.eq (const 0)) h (const 0))

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
