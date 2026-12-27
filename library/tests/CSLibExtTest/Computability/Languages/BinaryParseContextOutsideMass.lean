/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.BinaryParseContextOutsideMass
public meta import CSLibExt.Computability.Languages.BinaryParseContextOutsideMass

open ParseHole
private def term (q a : Bool) := (decide (q=a)).toNat
private def rule (q i j : Bool) := (decide (q=xor i j)).toNat
#guard inside term rule (.node (.leaf true) (.leaf false)) true == 1
#guard outside term rule (.left .hole (.leaf true)) (fun b => b.toNat) false == 1

-- `fill` at the root hole and in a right context, read through `inside`.
#guard inside term rule (fill .hole (.leaf true)) true == 1
#guard inside term rule (fill (.right (.leaf true) .hole) (.leaf true)) false == 1
-- `outside` at the root hole and in a right context.
#guard outside term rule .hole (fun b => b.toNat) true == 1
#guard outside term rule (.right (.leaf true) .hole) (fun b => b.toNat) false == 1
-- `weighted` at the root hole and in a right context.
#guard weighted term rule .hole (fun b => b.toNat) true == 1
#guard weighted term rule (.right (.leaf true) .hole) (fun b => b.toNat) false == 1

-- `pairing` on a right context: both sides count the one derivation of the filled shape.
example : (∑ q, (fun _ : Bool => 1) q * inside term rule (fill (.right (.leaf true) .hole)
    (.leaf true)) q) = ∑ q, outside term rule (.right (.leaf true) .hole) (fun _ => 1) q *
      inside term rule (.leaf true) q :=
  pairing term rule _ _ _
example : (∑ q, (fun _ : Bool => 1) q * inside term rule (fill (.right (.leaf true) .hole)
    (.leaf true)) q) = 1 := by decide

-- `marked`: forcing the hole label to `true` leaves a single product.
example : (∑ q, (fun _ : Bool => 1) q * weighted term rule (.right (.leaf true) .hole)
    (fun j => if j = true then inside term rule (.leaf true) j else 0) q) =
      outside term rule (.right (.leaf true) .hole) (fun _ => 1) true *
        inside term rule (.leaf true) true :=
  marked term rule _ _ _ _
