/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.PruferBounded.Prime
import MathlibExt.CategoryTheory.Abelian.Ext.PruferBounded.ChangeBound
import Mathlib.Tactic

noncomputable section
open CategoryTheory CategoryTheory.Abelian AddCommGrpCat AddCommGroup
open AddCommGrpCat.PruferBounded
namespace PruferBoundedTests
universe w
variable [HasExt.{w} AddCommGrpCat.{0}]

example (p : ℕ) [Fact p.Prime] : Ext.{w} (of (primaryComponent (AddCircle (1 : ℚ)) p))
    (of (ZMod p)) 1 ≃+ ZMod p := primeEquiv p
example (p r : ℕ) [Fact p.Prime] : (sequenceRow p r).ShortExact := shortExact p r
example (p r : ℕ) [Fact p.Prime] (hr : 0 < r) : IsEmpty (sequenceRow p r).Splitting :=
  nonsplit p r hr
example (p r : ℕ) [Fact p.Prime] (B : AddCommGrpCat.{0}) (hB : ∀ b : B, p ^ r • b = 0) (f) :
    boundedEquiv.{w} p r B hB (push p r B f) = f 1 := read_push ..
example (p r : ℕ) [Fact p.Prime] : boundedEquiv.{w} p r (of (ZMod (p ^ r)))
    (ZModModule.char_nsmul_eq_zero _) (shortExact p r).extClass = 1 := read_extClass ..
example (p : ℕ) [Fact p.Prime] : addOrderOf (push.{w} p 1 _
    (ofHom (ZMod.ringEquivCongr (pow_one p)).toAddEquiv.toAddMonoidHom)) = p := primeClass_order _

section
local instance primeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
-- The first arrow is normalized on rational residues, even for a negative numerator.
example : ((sequenceRow 2 3).f ((-3 : ℤ) : ZMod (2 ^ 3))).val =
    ((-3 / 8 : ℚ) : AddCircle (1 : ℚ)) := by
  convert left_value 2 3 (-3) using 1; norm_num

-- Quotient the cyclic kernel of order eight by reduction to order four. The class goes
-- to the unit class, not twice it; multiplication by two is on the middle group instead.
example : push.{w} 2 (2 + 1) _ (ofHom (ZMod.castHom (by decide : 2 ^ 2 ∣ 2 ^ (2 + 1))
    (ZMod (2 ^ 2))).toAddMonoidHom) = (shortExact 2 2).extClass := push_reduction 2 2 1

-- The extension coordinate is the marked value of the coefficient map, not its order.
private def pairMap : of (ZMod (2 ^ 2)) ⟶ of (ZMod 4 × ZMod 4) :=
  ofHom ((AddMonoidHom.id (ZMod 4)).prod (-(AddMonoidHom.id (ZMod 4))))
omit [HasExt.{w} AddCommGrpCat.{0}] in
private lemma pair_killed (x : ZMod 4 × ZMod 4) : 2 ^ 2 • x = 0 :=
  ZModModule.char_nsmul_eq_zero 4 x
example : boundedEquiv.{w} 2 2 (of (ZMod 4 × ZMod 4)) pair_killed
    (push 2 2 _ pairMap) = (1, 3) := by
  rw [read_push]; decide
example : (push.{w} 2 2 _ pairMap).comp (Ext.mk₀ (ofHom (AddMonoidHom.snd (ZMod 4) (ZMod 4))))
    (add_zero 1) = push 2 2 _ (ofHom (-(AddMonoidHom.id (ZMod 4)))) := by
  rw [push_natural]; rfl
example : boundedEquiv.{w} 2 3 (of (ZMod 4 × ZMod 4))
    (fun x => by rw [show 2 ^ 3 = 2 * 2 ^ 2 by decide, mul_smul, pair_killed, nsmul_zero])
    (push 2 2 _ pairMap) =
    (1, 3) := by rw [bound_independent 2 2 1 _ pair_killed, read_push]; decide

-- An infinite coefficient group, with arbitrary sequences and no finite-support restriction.
example : Ext.{w} (of (primaryComponent (AddCircle (1 : ℚ)) 2)) (of (ℕ → ZMod 4)) 1 ≃+
    (ℕ → ZMod 4) := boundedEquiv 2 2 _ (ZModModule.char_nsmul_eq_zero 4)

example : IsEmpty (sequenceRow 2 3).Splitting := nonsplit 2 3 (by decide)
example (b : ZMod 8) :
    (boundedEquiv.{w} 2 3 (of (ZMod 8)) (ZModModule.char_nsmul_eq_zero 8)).symm b =
    0 ↔ b = 0 := AddEquiv.map_eq_zero_iff _
end
end PruferBoundedTests
