/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Determine quadratic multiplier fibers at three five-power precisions -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def modu (i : Fin 3) : ℕ :=
  ![125, 625, 3125] i

private def unitC (i : Fin 3) (b : ℕ) : Prop :=
  b < modu i ∧ b % 5 ≠ 0

private def sig (i : Fin 3) (b : ℕ) : ℕ × ℕ :=
  let m := modu i;
  let a := 2 * b + m - 1;
  let t := ((b : ZMod m)⁻¹).val;
  ((2 * a + t) % m, (a * a + 2 * a * t) % m)

private def domainC (i : Fin 3) : Finset ℕ :=
  (Finset.range (modu i)).filter (fun b ↦ b % 5 ≠ 0)

private def fiber (i : Fin 3) (v : ℕ × ℕ) : Finset ℕ :=
  (domainC i).filter (fun b ↦ sig i b = v)

private def numS (i : Fin 3) (k : ℕ) : ℕ :=
  (((domainC i).image (sig i)).filter (fun v ↦ (fiber i v).card = k)).card

private def width (i : Fin 3) (j : Fin 4) : ℕ :=
  ![(![1, 5, 10, 0] : Fin 4 → ℕ), (![1, 5, 25, 0] : Fin 4 → ℕ), (![1, 5, 25, 50] : Fin 4 → ℕ)]
    i j

private def cuspV (i : Fin 3) : ℕ × ℕ :=
  (modu i - 6, 12)

private def peak (i : Fin 3) : ℕ :=
  ![10, 25, 50] i

private def pmax (i : Fin 3) : List (ℕ × ℕ) :=
  ![([(69, 12), (44, 12)] : List (ℕ × ℕ)), ([(619, 12)] : List (ℕ × ℕ)),
      ([(1869, 12), (1244, 12)] : List (ℕ × ℕ))]
    i

private def mass (i : Fin 3) (j : Fin 4) : ℕ :=
  ![(![75, 1, 2, 0] : Fin 4 → ℕ), (![375, 20, 1, 0] : Fin 4 → ℕ),
      (![1875, 100, 1, 2] : Fin 4 → ℕ)]
    i j

private theorem compat {R : Type*} [CommRing R] (b c u v : R) (hb : b * u = 1)
    (hc : c * v = 1) :
    (2 * (2 * b - 1) + u = 2 * (2 * c - 1) + v ∧
        (2 * b - 1) ^ 2 + 2 * (2 * b - 1) * u = (2 * c - 1) ^ 2 + 2 * (2 * c - 1) * v) ↔
      (b - c) * (4 * b * c - 1) = 0 ∧ (b - c) * (4 * b * c * (b + c - 1) + 2) = 0 := by
  constructor
  · rintro ⟨h1, h2⟩; constructor
    · linear_combination b * c * h1 - c * hb + b * hc
    · linear_combination b * c * h2 - (4 * b - 2) * c * hb + (4 * c - 2) * b * hc
  · rintro ⟨h1, h2⟩; constructor
    · let e := 2 * (2 * b - 1) + u - (2 * (2 * c - 1) + v)
      have h : b * c * e = 0 := by unfold e; linear_combination h1 + c * hb - b * hc
      have he : e = 0 := by linear_combination u * v * h - (e * c * v) * hb - e * hc
      exact sub_eq_zero.mp he
    · have h :
        b * c *
            ((2 * b - 1) ^ 2 + 2 * (2 * b - 1) * u -
              ((2 * c - 1) ^ 2 + 2 * (2 * c - 1) * v)) =
          0 :=
        by linear_combination h2 + (4 * b - 2) * c * hb - (4 * c - 2) * b * hc
      linear_combination
        u * v * h -
            (((2 * b - 1) ^ 2 + 2 * (2 * b - 1) * u -
                    ((2 * c - 1) ^ 2 + 2 * (2 * c - 1) * v)) *
                  c *
                v) *
              hb -
          ((2 * b - 1) ^ 2 + 2 * (2 * b - 1) * u - ((2 * c - 1) ^ 2 + 2 * (2 * c - 1) * v)) *
            hc

private def asResidue (i : Fin 3) (b : ℕ) : ZMod (modu i) × ZMod (modu i) :=
  let x : ZMod (modu i) := b;
  let a := 2 * x - 1;
  let y := x⁻¹;
  (2 * a + y, a ^ 2 + 2 * a * y)

private theorem castSig (i : Fin 3) (b : ℕ) :
    (((sig i b).1 : ZMod (modu i)), ((sig i b).2 : ZMod (modu i))) = asResidue i b := by
  have nz : NeZero (modu i) := ⟨by fin_cases i <;> decide⟩
  have up : 1 ≤ 2 * b + modu i := by have h := nz.out; omega
  simp only [sig, asResidue, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub up,
    Nat.cast_one, Nat.cast_ofNat, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val, pow_two]

private theorem mag (i : Fin 3) (b : ℕ) : (sig i b).1 < modu i ∧ (sig i b).2 < modu i := by
  have h : 0 < modu i := by fin_cases i <;> decide
  exact ⟨Nat.mod_lt _ h, Nat.mod_lt _ h⟩

private theorem injP (i : Fin 3) {v w : ℕ × ℕ}
    (h : (v.1 : ZMod (modu i)) = (w.1 : ZMod (modu i)))
    (j : (v.2 : ZMod (modu i)) = (w.2 : ZMod (modu i))) (hv : v.1 < modu i ∧ v.2 < modu i)
    (hw : w.1 < modu i ∧ w.2 < modu i) : v = w := by
  have eq (a b : ℕ) (he : (a : ZMod (modu i)) = b) (ha : a < modu i) (hb : b < modu i) :
    a = b := by
    have k := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    change a % modu i = b % modu i at k;
    simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using k
  exact Prod.ext (eq _ _ h hv.1 hw.1) (eq _ _ j hv.2 hw.2)

private theorem exactP (i : Fin 3) (b c : ℕ) (hb : unitC i b) (hc : unitC i c) :
    let z : ZMod (modu i) := b;
    let w : ZMod (modu i) := c;
    (sig i b = sig i c ↔
      (z - w) * (4 * z * w - 1) = 0 ∧ (z - w) * (4 * z * w * (z + w - 1) + 2) = 0) := by
  have hunit (v : ℕ) (h : unitC i v) : v.Coprime (modu i) := by
    have hp : ¬5 ∣ v := by intro dv; exact h.2 (Nat.mod_eq_zero_of_dvd dv)
    have h5 : Nat.Coprime v 5 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hp)
    fin_cases i <;>
      first
      | exact h5.pow_right 3
      | exact h5.pow_right 4
      | exact h5.pow_right 5
  have hu (v : ℕ) (h : unitC i v) : (v : ZMod (modu i)) * (v : ZMod (modu i))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr (hunit v h))
  have eq := compat (b : ZMod (modu i)) c _ _ (hu b hb) (hu c hc); dsimp only
  rw [← eq];
  change
    sig i b = sig i c ↔
      (asResidue i b).1 = (asResidue i c).1 ∧ (asResidue i b).2 = (asResidue i c).2
  rw [← castSig i b, ← castSig i c]; constructor
  · intro he; rw [he]; exact ⟨rfl, rfl⟩
  · rintro ⟨a, d⟩; exact injP i a d (mag i b) (mag i c)

private def off (i : Fin 3) : ℕ :=
  ![0, 125, 750] i

private def key0b0 (v : ℕ) : ℕ :=
  (if v < 1115 then
    (if v < 350 then
      (if v < 300 then (if v < 275 then 1 else 65) else (if v < 325 then 129 else 193))
    else
      (if v < 465 then (if v < 378 then 257 else 321) else (if v < 1013 then 385 else 449)))
  else
    (if v < 2283 then
      (if v < 1715 then (if v < 1648 then 513 else 577) else (if v < 2265 then 641 else 705))
    else
      (if v < 2918 then (if v < 2890 then 769 else 833)
      else (if v < 3553 then 897 else 961))))

private def key0b1 (v : ℕ) : ℕ :=
  (if v < 6015 then
    (if v < 4840 then
      (if v < 4240 then (if v < 4188 then 1025 else 1089)
      else (if v < 4823 then 1153 else 1217))
    else
      (if v < 5458 then (if v < 5390 then 1281 else 1345)
      else (if v < 5512 then 1409 else 1482)))
  else
    (if v < 6530 then
      (if v < 6505 then (if v < 6093 then 2113 else 2177)
      else (if v < 6520 then 2241 else 2305))
    else
      (if v < 6555 then (if v < 6545 then 2369 else 2433)
      else (if v < 6570 then 2497 else 2561))))

private def key0b2 (v : ℕ) : ℕ :=
  (if v < 7965 then
    (if v < 6715 then
      (if v < 6605 then (if v < 6595 then 2625 else 2689)
      else (if v < 6620 then 2753 else 2817))
    else
      (if v < 7363 then (if v < 6728 then 2881 else 2945)
      else (if v < 7365 then 3009 else 3073)))
  else
    (if v < 8637 then
      (if v < 8508 then (if v < 7998 then 3137 else 3201)
      else (if v < 8515 then 3265 else 3329))
    else
      (if v < 9143 then (if v < 9140 then 3402 else 4033)
      else (if v < 9635 then 4097 else 4161))))

private def key0b3 (v : ℕ) : ℕ :=
  (if v < 9740 then
    (if v < 9690 then
      (if v < 9665 then (if v < 9660 then 4225 else 4289)
      else (if v < 9685 then 4353 else 4417))
    else
      (if v < 9715 then (if v < 9710 then 4481 else 4545)
      else (if v < 9735 then 4609 else 4673)))
  else
    (if v < 10490 then
      (if v < 9840 then (if v < 9778 then 4737 else 4801)
      else (if v < 10413 then 4865 else 4929))
    else
      (if v < 11090 then (if v < 11048 then 4993 else 5057)
      else (if v < 11640 then 5121 else 5185))))

private def key0b4 (v : ℕ) : ℕ :=
  (if v < 14215 then
    (if v < 12953 then (if v < 12265 then 5249 else (if v < 12318 then 5313 else 5377))
    else
      (if v < 13588 then (if v < 12965 then 5441 else 5505)
      else (if v < 13615 then 5569 else 5633)))
  else
    (if v < 14858 then (if v < 14223 then 5697 else (if v < 14765 then 5761 else 5825))
    else
      (if v < 15390 then (if v < 14887 then 5889 else 5957)
      else (if v < 15493 then 6273 else 6337))))

private def lookup0 (v : ℕ) : ℕ :=
  (if v < 6580 then (if v < 3590 then key0b0 v else key0b1 v)
  else (if v < 9640 then key0b2 v else (if v < 11683 then key0b3 v else key0b4 v)))

private def key1b0 (v : ℕ) : ℕ :=
  (if v < 1450 then
    (if v < 1350 then
      (if v < 1300 then (if v < 1275 then 1 else 65) else (if v < 1325 then 129 else 193))
    else
      (if v < 1400 then (if v < 1375 then 257 else 321) else (if v < 1425 then 385 else 449)))
  else
    (if v < 1550 then
      (if v < 1500 then (if v < 1475 then 513 else 577) else (if v < 1525 then 641 else 705))
    else
      (if v < 1600 then (if v < 1575 then 769 else 833)
      else (if v < 1625 then 897 else 961))))

private def key1b1 (v : ℕ) : ℕ :=
  (if v < 1850 then
    (if v < 1750 then
      (if v < 1700 then (if v < 1675 then 1025 else 1089)
      else (if v < 1725 then 1153 else 1217))
    else
      (if v < 1800 then (if v < 1775 then 1281 else 1345)
      else (if v < 1825 then 1409 else 1473)))
  else
    (if v < 5365 then
      (if v < 2340 then (if v < 1878 then 1537 else 1601)
      else (if v < 5263 then 1665 else 1729))
    else
      (if v < 8465 then (if v < 8273 then 1793 else 1857)
      else (if v < 11390 then 1921 else 1985))))

private def key1b2 (v : ℕ) : ℕ :=
  (if v < 23948 then
    (if v < 17590 then
      (if v < 14793 then (if v < 14515 then 2049 else 2113)
      else (if v < 17553 then 2177 else 2241))
    else
      (if v < 20990 then (if v < 20938 then 2305 else 2369)
      else (if v < 23840 then 2433 else 2497)))
  else
    (if v < 27762 then
      (if v < 27458 then (if v < 27140 then 2561 else 2625)
      else (if v < 27637 then 2689 else 2757))
    else
      (if v < 30468 then (if v < 30015 then 3077 else 3393)
      else (if v < 32580 then 3457 else 3521))))

private def key1b3 (v : ℕ) : ℕ :=
  (if v < 33120 then
    (if v < 32870 then
      (if v < 32745 then (if v < 32705 then 3585 else 3649)
      else (if v < 32830 then 3713 else 3777))
    else
      (if v < 32995 then (if v < 32955 then 3841 else 3905)
      else (if v < 33080 then 3969 else 4033)))
  else
    (if v < 36615 then
      (if v < 33465 then (if v < 33228 then 4097 else 4161)
      else (if v < 36613 then 4225 else 4289))
    else
      (if v < 39840 then (if v < 39623 then 4353 else 4417)
      else (if v < 42508 then 4481 else 4545))))

private def key1b4 (v : ℕ) : ℕ :=
  (if v < 48365 then
    (if v < 46143 then
      (if v < 43387 then (if v < 43137 then 4609 else 4677)
      else (if v < 46140 then 4997 else 5313))
    else
      (if v < 48240 then (if v < 48185 then 5377 else 5441)
      else (if v < 48310 then 5505 else 5569)))
  else
    (if v < 48615 then
      (if v < 48490 then (if v < 48435 then 5633 else 5697)
      else (if v < 48560 then 5761 else 5825))
    else
      (if v < 48740 then (if v < 48685 then 5889 else 5953)
      else (if v < 48903 then 6017 else 6081))))

private def key1b5 (v : ℕ) : ℕ :=
  (if v < 61818 then
    (if v < 55298 then
      (if v < 52288 then (if v < 52240 then 6145 else 6209)
      else (if v < 55215 then 6273 else 6337))
    else
      (if v < 58640 then (if v < 58183 then 6401 else 6465)
      else (if v < 61640 then 6529 else 6593)))
  else
    (if v < 67963 then
      (if v < 64590 then (if v < 64578 then 6657 else 6721)
      else (if v < 67865 then 6785 else 6849))
    else
      (if v < 71215 then (if v < 70973 then 6913 else 6977)
      else (if v < 73765 then 7041 else 7105))))

private def key1b6 (v : ℕ) : ℕ :=
  (if v < 86648 then
    (if v < 80465 then
      (if v < 77493 then (if v < 77140 then 7169 else 7233)
      else (if v < 80253 then 7297 else 7361))
    else
      (if v < 83638 then (if v < 83490 then 7425 else 7489)
      else (if v < 86590 then 7553 else 7617)))
  else
    (if v < 92640 then
      (if v < 89533 then (if v < 89515 then 7681 else 7745)
      else (if v < 92543 then 7809 else 7873))
    else
      (if v < 95928 then (if v < 95715 then 7937 else 8001)
      else (if v < 99115 then 8065 else 8129))))

private def key1b7 (v : ℕ) : ℕ :=
  (if v < 108218 then
    (if v < 105265 then
      (if v < 102323 then (if v < 101965 then 8193 else 8257)
      else (if v < 105208 then 8321 else 8385))
    else
      (if v < 105887 then (if v < 105762 then 8449 else 8517)
      else (if v < 108140 then 8837 else 9153)))
  else
    (if v < 110805 then
      (if v < 110680 then (if v < 110645 then 9217 else 9281)
      else (if v < 110770 then 9345 else 9409))
    else
      (if v < 110930 then (if v < 110895 then 9473 else 9537)
      else (if v < 111020 then 9601 else 9665))))

private def key1b8 (v : ℕ) : ℕ :=
  (if v < 117998 then
    (if v < 111603 then
      (if v < 111180 then (if v < 111145 then 9729 else 9793)
      else (if v < 111590 then 9857 else 9921))
    else
      (if v < 114988 then (if v < 114740 then 9985 else 10049)
      else (if v < 117965 then 10113 else 10177)))
  else
    (if v < 121512 then
      (if v < 121015 then (if v < 120883 then 10241 else 10305)
      else (if v < 121262 then 10369 else 10437))
    else
      (if v < 124265 then (if v < 123893 then 10757 else 11073)
      else (if v < 126315 then 11137 else 11201))))

private def key1b9 (v : ℕ) : ℕ :=
  (if v < 126860 then
    (if v < 126610 then
      (if v < 126485 then (if v < 126440 then 11265 else 11329)
      else (if v < 126565 then 11393 else 11457))
    else
      (if v < 126735 then (if v < 126690 then 11521 else 11585)
      else (if v < 126815 then 11649 else 11713)))
  else
    (if v < 130365 then
      (if v < 127465 then (if v < 127278 then 11777 else 11841)
      else (if v < 130038 then 11905 else 11969))
    else
      (if v < 133673 then (if v < 133340 then 12033 else 12097)
      else (if v < 136558 then 12161 else 12225))))

private def key1b10 (v : ℕ) : ℕ :=
  (if v < 149348 then
    (if v < 142953 then
      (if v < 139765 then (if v < 139568 then 12289 else 12353)
      else (if v < 142715 then 12417 else 12481))
    else
      (if v < 145990 then (if v < 145713 then 12545 else 12609)
      else (if v < 149340 then 12673 else 12737)))
  else
    (if v < 155265 then
      (if v < 152233 then (if v < 151890 then 12801 else 12865)
      else (if v < 155243 then 12929 else 12993))
    else
      (if v < 158628 then (if v < 158590 then 13057 else 13121)
      else (if v < 161388 then 13185 else 13249))))

private def key1b11 (v : ℕ) : ℕ :=
  (if v < 174303 then
    (if v < 167908 then
      (if v < 164715 then (if v < 164398 then 13313 else 13377)
      else (if v < 167640 then 13441 else 13505))
    else
      (if v < 170918 then (if v < 170765 then 13569 else 13633)
      else (if v < 173840 then 13697 else 13761)))
  else
    (if v < 180090 then
      (if v < 177240 then (if v < 177063 then 13825 else 13889)
      else (if v < 180073 then 13953 else 14017))
    else
      (if v < 183583 then (if v < 183390 then 14081 else 14145)
      else (if v < 183887 then 14209 else 14277))))

private def key1b12 (v : ℕ) : ℕ :=
  (if v < 189045 then
    (if v < 188795 then
      (if v < 186593 then (if v < 186265 then 14597 else 14913)
      else (if v < 188780 then 14977 else 15041))
    else
      (if v < 188920 then (if v < 188905 then 15105 else 15169)
      else (if v < 189030 then 15233 else 15297)))
  else
    (if v < 189295 then
      (if v < 189170 then (if v < 189155 then 15361 else 15425)
      else (if v < 189280 then 15489 else 15553))
    else
      (if v < 189978 then (if v < 189715 then 15617 else 15681)
      else (if v < 192738 then 15745 else 15809))))

private def key1b13 (v : ℕ) : ℕ :=
  (if v < 202390 then
    (if v < 199258 then
      (if v < 196090 then (if v < 195748 then 15873 else 15937)
      else (if v < 199140 then 16001 else 16065))
    else
      (if v < 199637 then (if v < 199387 then 16129 else 16197)
      else (if v < 202268 then 16517 else 16833)))
  else
    (if v < 204535 then
      (if v < 204410 then (if v < 204390 then 16897 else 16961)
      else (if v < 204515 then 17025 else 17089))
    else
      (if v < 204660 then (if v < 204640 then 17153 else 17217)
      else (if v < 204765 then 17281 else 17345))))

private def key1b14 (v : ℕ) : ℕ :=
  (if v < 211465 then
    (if v < 205590 then
      (if v < 204910 then (if v < 204890 then 17409 else 17473)
      else (if v < 205028 then 17537 else 17601))
    else
      (if v < 208490 then (if v < 208413 then 17665 else 17729)
      else (if v < 211423 then 17793 else 17857)))
  else
    (if v < 217943 then
      (if v < 214933 then (if v < 214890 then 17921 else 17985)
      else (if v < 217890 then 18049 else 18113))
    else
      (if v < 220840 then (if v < 220703 then 18177 else 18241)
      else (if v < 224088 then 18305 else 18369))))

private def key1b15 (v : ℕ) : ℕ :=
  (if v < 236715 then
    (if v < 230608 then
      (if v < 227465 then (if v < 227098 then 18433 else 18497)
      else (if v < 230015 then 18561 else 18625))
    else
      (if v < 233618 then (if v < 233390 then 18689 else 18753)
      else (if v < 236378 then 18817 else 18881)))
  else
    (if v < 242840 then
      (if v < 239763 then (if v < 239740 then 18945 else 19009)
      else (if v < 242773 then 19073 else 19137))
    else
      (if v < 245765 then (if v < 245658 then 19201 else 19265)
      else (if v < 248890 then 19329 else 19393))))

private def key1b16 (v : ℕ) : ℕ :=
  (if v < 261515 then
    (if v < 255438 then
      (if v < 252053 then (if v < 251965 then 19457 else 19521)
      else (if v < 255365 then 19585 else 19649))
    else
      (if v < 258448 then (if v < 258215 then 19713 else 19777)
      else (if v < 261333 then 19841 else 19905)))
  else
    (if v < 264968 then
      (if v < 262137 then (if v < 262012 then 19969 else 20037)
      else (if v < 264390 then 20357 else 20673))
    else
      (if v < 266945 then (if v < 266880 then 20737 else 20801)
      else (if v < 267005 then 20865 else 20929))))

private def key1b17 (v : ℕ) : ℕ :=
  (if v < 267840 then
    (if v < 267320 then
      (if v < 267195 then (if v < 267130 then 20993 else 21057)
      else (if v < 267255 then 21121 else 21185))
    else
      (if v < 267445 then (if v < 267380 then 21249 else 21313)
      else (if v < 267728 then 21377 else 21441)))
  else
    (if v < 274215 then
      (if v < 271113 then (if v < 270990 then 21505 else 21569)
      else (if v < 274123 then 21633 else 21697))
    else
      (if v < 277265 then (if v < 277008 then 21761 else 21825)
      else (if v < 277512 then 21889 else 21957))))

private def key1b18 (v : ℕ) : ℕ :=
  (if v < 282840 then
    (if v < 282590 then
      (if v < 280515 then (if v < 280018 then 22277 else 22593)
      else (if v < 282585 then 22657 else 22721))
    else
      (if v < 282715 then (if v < 282710 then 22785 else 22849)
      else (if v < 282835 then 22913 else 22977)))
  else
    (if v < 283090 then
      (if v < 282965 then (if v < 282960 then 23041 else 23105)
      else (if v < 283085 then 23169 else 23233))
    else
      (if v < 283715 then (if v < 283403 then 23297 else 23361)
      else (if v < 286615 then 23425 else 23489))))

private def key1b19 (v : ℕ) : ℕ :=
  (if v < 299078 then
    (if v < 293015 then
      (if v < 289798 then (if v < 289590 then 23553 else 23617)
      else (if v < 292683 then 23681 else 23745))
    else
      (if v < 296015 then (if v < 295693 then 23809 else 23873)
      else (if v < 298965 then 23937 else 24001)))
  else
    (if v < 305590 then
      (if v < 302463 then (if v < 302240 then 24065 else 24129)
      else (if v < 305473 then 24193 else 24257))
    else
      (if v < 308358 then (if v < 308140 then 24321 else 24385)
      else (if v < 311368 then 24449 else 24513))))

private def key1b20 (v : ℕ) : ℕ :=
  (if v < 324033 then
    (if v < 317865 then
      (if v < 314840 then (if v < 314753 then 24577 else 24641)
      else (if v < 317513 then 24705 else 24769))
    else
      (if v < 321148 then (if v < 320965 then 24833 else 24897)
      else (if v < 323890 then 24961 else 25025)))
  else
    (if v < 330428 then
      (if v < 327043 then (if v < 327015 then 25089 else 25153)
      else (if v < 330090 then 25217 else 25281))
    else
      (if v < 333490 then (if v < 333188 then 25345 else 25409)
      else (if v < 336340 then 25473 else 25537))))

private def key1b21 (v : ℕ) : ℕ :=
  (if v < 345105 then
    (if v < 340262 then
      (if v < 339708 then (if v < 339640 then 25601 else 25665)
      else (if v < 340137 then 25729 else 25797))
    else
      (if v < 342718 then (if v < 342515 then 26117 else 26433)
      else (if v < 345095 then 26497 else 26561)))
  else
    (if v < 345355 then
      (if v < 345230 then (if v < 345220 then 26625 else 26689)
      else (if v < 345345 then 26753 else 26817))
    else
      (if v < 345480 then (if v < 345470 then 26881 else 26945)
      else (if v < 345595 then 27009 else 27073))))

private def key1b22 (v : ℕ) : ℕ :=
  (if v < 355390 then
    (if v < 349115 then
      (if v < 346103 then (if v < 345965 then 27137 else 27201)
      else (if v < 348863 then 27265 else 27329))
    else
      (if v < 352498 then (if v < 352340 then 27393 else 27457)
      else (if v < 355383 then 27521 else 27585)))
  else
    (if v < 358640 then
      (if v < 355887 then (if v < 355637 then 27649 else 27717)
      else (if v < 358393 then 28037 else 28353))
    else
      (if v < 360665 then (if v < 360635 then 28417 else 28481)
      else (if v < 360760 then 28545 else 28609))))

private def key1b23 (v : ℕ) : ℕ :=
  (if v < 361840 then
    (if v < 361040 then
      (if v < 360915 then (if v < 360885 then 28673 else 28737)
      else (if v < 361010 then 28801 else 28865))
    else
      (if v < 361165 then (if v < 361135 then 28929 else 28993)
      else (if v < 361778 then 29057 else 29121)))
  else
    (if v < 367715 then
      (if v < 364740 then (if v < 364538 then 29185 else 29249)
      else (if v < 367548 then 29313 else 29377))
    else
      (if v < 371140 then (if v < 371058 then 29441 else 29505)
      else (if v < 374068 then 29569 else 29633))))

private def key1b24 (v : ℕ) : ℕ :=
  (if v < 383715 then
    (if v < 380213 then (if v < 377090 then 29697 else (if v < 377453 then 29761 else 29825))
    else (if v < 380365 then 29889 else (if v < 383223 then 29953 else 30017)))
  else
    (if v < 386887 then (if v < 386265 then 30081 else (if v < 386733 then 30145 else 30209))
    else (if v < 389640 then 30297 else (if v < 389743 then 31873 else 31937))))

private def lookup1 (v : ℕ) : ℕ :=
  (if v < 184012 then
    (if v < 73858 then
      (if v < 32620 then
        (if v < 1650 then key1b0 v else (if v < 11783 then key1b1 v else key1b2 v))
      else (if v < 42890 then key1b3 v else (if v < 49340 then key1b4 v else key1b5 v)))
    else
      (if v < 126360 then
        (if v < 99313 then key1b6 v else (if v < 111055 then key1b7 v else key1b8 v))
      else (if v < 136765 then key1b9 v else (if v < 161615 then key1b10 v else key1b11 v))))
  else
    (if v < 277762 then
      (if v < 224115 then
        (if v < 192865 then key1b12 v else (if v < 204785 then key1b13 v else key1b14 v))
      else (if v < 249293 then key1b15 v else (if v < 267070 then key1b16 v else key1b17 v)))
    else
      (if v < 336823 then
        (if v < 286788 then key1b18 v else (if v < 311515 then key1b19 v else key1b20 v))
      else
        (if v < 360790 then (if v < 345605 then key1b21 v else key1b22 v)
        else (if v < 374140 then key1b23 v else key1b24 v)))))

private def key2b0 (v : ℕ) : ℕ :=
  (if v < 7250 then
    (if v < 6750 then
      (if v < 6500 then (if v < 6375 then 1 else 65) else (if v < 6625 then 129 else 193))
    else
      (if v < 7000 then (if v < 6875 then 257 else 321) else (if v < 7125 then 385 else 449)))
  else
    (if v < 7750 then
      (if v < 7500 then (if v < 7375 then 513 else 577) else (if v < 7625 then 641 else 705))
    else
      (if v < 8000 then (if v < 7875 then 769 else 833)
      else (if v < 8125 then 897 else 961))))

private def key2b1 (v : ℕ) : ℕ :=
  (if v < 9250 then
    (if v < 8750 then
      (if v < 8500 then (if v < 8375 then 1025 else 1089)
      else (if v < 8625 then 1153 else 1217))
    else
      (if v < 9000 then (if v < 8875 then 1281 else 1345)
      else (if v < 9125 then 1409 else 1473)))
  else
    (if v < 26615 then
      (if v < 11715 then (if v < 9378 then 1537 else 1601)
      else (if v < 26513 then 1665 else 1729))
    else
      (if v < 42840 then (if v < 40773 then 1793 else 1857)
      else (if v < 57640 then 1921 else 1985))))

private def key2b2 (v : ℕ) : ℕ :=
  (if v < 121448 then
    (if v < 87590 then
      (if v < 73543 then (if v < 72640 then 2049 else 2113)
      else (if v < 87553 then 2177 else 2241))
    else
      (if v < 105313 then (if v < 103490 then 2305 else 2369)
      else (if v < 119465 then 2433 else 2497)))
  else
    (if v < 140137 then
      (if v < 135890 then (if v < 135583 then 2561 else 2625)
      else (if v < 138387 then 2689 else 2757))
    else
      (if v < 152343 then (if v < 151265 then 3077 else 3393)
      else (if v < 162580 then 3457 else 3521))))

private def key2b3 (v : ℕ) : ℕ :=
  (if v < 165495 then
    (if v < 164245 then
      (if v < 163620 then (if v < 163205 then 3585 else 3649)
      else (if v < 163830 then 3713 else 3777))
    else
      (if v < 164870 then (if v < 164455 then 3841 else 3905)
      else (if v < 165080 then 3969 else 4033)))
  else
    (if v < 184113 then
      (if v < 168465 then (if v < 165728 then 4097 else 4161)
      else (if v < 182240 then 4225 else 4289))
    else
      (if v < 198998 then (if v < 197965 then 4353 else 4417)
      else (if v < 212890 then 4481 else 4545))))

private def key2b4 (v : ℕ) : ℕ :=
  (if v < 241615 then
    (if v < 231143 then
      (if v < 217762 then (if v < 216887 then 4609 else 4677)
      else (if v < 228640 then 4997 else 5313))
    else
      (if v < 240990 then (if v < 240810 then 5377 else 5441)
      else (if v < 241435 then 5505 else 5569)))
  else
    (if v < 242865 then
      (if v < 242240 then (if v < 242060 then 5633 else 5697)
      else (if v < 242685 then 5761 else 5825))
    else
      (if v < 243490 then (if v < 243310 then 5889 else 5953)
      else (if v < 243903 then 6017 else 6081))))

private def key2b5 (v : ℕ) : ℕ :=
  (if v < 307890 then
    (if v < 276548 then
      (if v < 259788 then (if v < 259740 then 6145 else 6209)
      else (if v < 275215 then 6273 else 6337))
    else
      (if v < 291765 then (if v < 290683 then 6401 else 6465)
      else (if v < 306818 then 6529 else 6593)))
  else
    (if v < 339115 then
      (if v < 323340 then (if v < 322078 then 6657 else 6721)
      else (if v < 338588 then 6785 else 6849))
    else
      (if v < 354340 then (if v < 354098 then 6913 else 6977)
      else (if v < 369390 then 7041 else 7105))))

private def key2b6 (v : ℕ) : ℕ :=
  (if v < 432215 then
    (if v < 400465 then
      (if v < 385890 then (if v < 385618 then 7169 else 7233)
      else (if v < 400253 then 7297 else 7361))
    else
      (if v < 417388 then (if v < 417240 then 7425 else 7489)
      else (if v < 431648 then 7553 else 7617)))
  else
    (if v < 464418 then
      (if v < 448908 then (if v < 448890 then 7681 else 7745)
      else (if v < 462640 then 7809 else 7873))
    else
      (if v < 479465 then (if v < 478428 then 7937 else 8001)
      else (if v < 494115 then 8065 else 8129))))

private def key2b7 (v : ℕ) : ℕ :=
  (if v < 543218 then
    (if v < 527140 then
      (if v < 512323 then (if v < 511965 then 8193 else 8257)
      else (if v < 526458 then 8321 else 8385))
    else
      (if v < 530887 then (if v < 528262 then 8449 else 8517)
      else (if v < 541265 then 8837 else 9153)))
  else
    (if v < 554305 then
      (if v < 553680 then (if v < 553645 then 9217 else 9281)
      else (if v < 554270 then 9345 else 9409))
    else
      (if v < 554930 then (if v < 554895 then 9473 else 9537)
      else (if v < 555520 then 9601 else 9665))))

private def key2b8 (v : ℕ) : ℕ :=
  (if v < 590465 then
    (if v < 557215 then
      (if v < 556180 then (if v < 556145 then 9729 else 9793)
      else (if v < 556603 then 9857 else 9921))
    else
      (if v < 574988 then (if v < 572865 then 9985 else 10049)
      else (if v < 589873 then 10113 else 10177)))
  else
    (if v < 608387 then
      (if v < 604140 then (if v < 604008 then 10241 else 10305)
      else (if v < 606887 then 10369 else 10437))
    else
      (if v < 621765 then (if v < 618893 then 10757 else 11073)
      else (if v < 631440 then 11137 else 11201))))

private def key2b9 (v : ℕ) : ℕ :=
  (if v < 633985 then
    (if v < 632735 then
      (if v < 632110 then (if v < 632065 then 11265 else 11329)
      else (if v < 632690 then 11393 else 11457))
    else
      (if v < 633360 then (if v < 633315 then 11521 else 11585)
      else (if v < 633940 then 11649 else 11713)))
  else
    (if v < 650663 then
      (if v < 636840 then (if v < 634778 then 11777 else 11841)
      else (if v < 650365 then 11905 else 11969))
    else
      (if v < 667715 then (if v < 667423 then 12033 else 12097)
      else (if v < 681558 then 12161 else 12225))))

private def key2b10 (v : ℕ) : ℕ :=
  (if v < 746840 then
    (if v < 715215 then
      (if v < 697890 then (if v < 697693 then 12289 else 12353)
      else (if v < 712953 then 12417 else 12481))
    else
      (if v < 729740 then (if v < 729463 then 12545 else 12609)
      else (if v < 744973 then 12673 else 12737)))
  else
    (if v < 776493 then
      (if v < 762233 then (if v < 760640 then 12801 else 12865)
      else (if v < 775890 then 12929 else 12993))
    else
      (if v < 792340 then (if v < 791128 then 13057 else 13121)
      else (if v < 807865 then 13185 else 13249))))

private def key2b11 (v : ℕ) : ℕ :=
  (if v < 871340 then
    (if v < 840140 then
      (if v < 824715 then (if v < 822523 then 13313 else 13377)
      else (if v < 839783 then 13441 else 13505))
    else
      (if v < 855765 then (if v < 855293 then 13569 else 13633)
      else (if v < 869303 then 13697 else 13761)))
  else
    (if v < 901340 then
      (if v < 887063 then (if v < 884740 then 13825 else 13889)
      else (if v < 900073 then 13953 else 14017))
    else
      (if v < 918390 then (if v < 917333 then 14081 else 14145)
      else (if v < 919512 then 14209 else 14277))))

private def key2b12 (v : ℕ) : ℕ :=
  (if v < 945280 then
    (if v < 944030 then
      (if v < 934093 then (if v < 931265 then 14597 else 14913)
      else (if v < 943795 then 14977 else 15041))
    else
      (if v < 944655 then (if v < 944420 then 15105 else 15169)
      else (if v < 945045 then 15233 else 15297)))
  else
    (if v < 946530 then
      (if v < 945905 then (if v < 945670 then 15361 else 15425)
      else (if v < 946295 then 15489 else 15553))
    else
      (if v < 949090 then (if v < 947478 then 15617 else 15681)
      else (if v < 962738 then 15745 else 15809))))

private def key2b13 (v : ℕ) : ℕ :=
  (if v < 1011765 then
    (if v < 995390 then
      (if v < 980748 then (if v < 979840 then 15873 else 15937)
      else (if v < 994883 then 16001 else 16065))
    else
      (if v < 999012 then (if v < 996887 then 16129 else 16197)
      else (if v < 1009768 then 16517 else 16833)))
  else
    (if v < 1022765 then
      (if v < 1022140 then (if v < 1021910 then 16897 else 16961)
      else (if v < 1022535 then 17025 else 17089))
    else
      (if v < 1023390 then (if v < 1023160 then 17153 else 17217)
      else (if v < 1023785 then 17281 else 17345))))

private def key2b14 (v : ℕ) : ℕ :=
  (if v < 1058298 then
    (if v < 1025653 then
      (if v < 1024640 then (if v < 1024410 then 17409 else 17473)
      else (if v < 1025590 then 17537 else 17601))
    else
      (if v < 1041538 then (if v < 1040990 then 17665 else 17729)
      else (if v < 1057090 then 17793 else 17857)))
  else
    (if v < 1088568 then
      (if v < 1074265 then (if v < 1072433 then 17921 else 17985)
      else (if v < 1087890 then 18049 else 18113))
    else
      (if v < 1103965 then (if v < 1103828 then 18177 else 18241)
      else (if v < 1120338 then 18305 else 18369))))

private def key2b15 (v : ℕ) : ℕ :=
  (if v < 1184215 then
    (if v < 1153108 then
      (if v < 1136215 then (if v < 1135848 then 18433 else 18497)
      else (if v < 1151890 then 18561 else 18625))
    else
      (if v < 1167368 then (if v < 1165890 then 18689 else 18753)
      else (if v < 1182003 then 18817 else 18881)))
  else
    (if v < 1214090 then
      (if v < 1199138 then (if v < 1198490 then 18945 else 19009)
      else (if v < 1213398 then 19073 else 19137))
    else
      (if v < 1230658 then (if v < 1228265 then 19201 else 19265)
      else (if v < 1245765 then 19329 else 19393))))

private def key2b16 (v : ℕ) : ℕ :=
  (if v < 1308208 then
    (if v < 1277938 then
      (if v < 1260178 then (if v < 1260090 then 19457 else 19521)
      else (if v < 1275365 then 19585 else 19649))
    else
      (if v < 1290948 then (if v < 1290715 then 19713 else 19777)
      else (if v < 1306515 then 19841 else 19905)))
  else
    (if v < 1324968 then
      (if v < 1310762 then (if v < 1309637 then 19969 else 20037)
      else (if v < 1324390 then 20357 else 20673))
    else
      (if v < 1334880 then (if v < 1334695 then 20737 else 20801)
      else (if v < 1335320 then 20865 else 20929))))

private def key2b17 (v : ℕ) : ℕ :=
  (if v < 1338353 then
    (if v < 1336755 then
      (if v < 1336130 then (if v < 1335945 then 20993 else 21057)
      else (if v < 1336570 then 21121 else 21185))
    else
      (if v < 1337380 then (if v < 1337195 then 21249 else 21313)
      else (if v < 1337840 then 21377 else 21441)))
  else
    (if v < 1371623 then
      (if v < 1354115 then (if v < 1353613 then 21505 else 21569)
      else (if v < 1369215 then 21633 else 21697))
    else
      (if v < 1386640 then (if v < 1385758 then 21761 else 21825)
      else (if v < 1389637 then 21889 else 21957))))

private def key2b18 (v : ℕ) : ℕ :=
  (if v < 1414340 then
    (if v < 1413090 then
      (if v < 1401765 then (if v < 1400643 then 22277 else 22593)
      else (if v < 1412710 then 22657 else 22721))
    else
      (if v < 1413715 then (if v < 1413335 then 22785 else 22849)
      else (if v < 1413960 then 22913 else 22977)))
  else
    (if v < 1415590 then
      (if v < 1414965 then (if v < 1414585 then 23041 else 23105)
      else (if v < 1415210 then 23169 else 23233))
    else
      (if v < 1417465 then (if v < 1416528 then 23297 else 23361)
      else (if v < 1431615 then 23425 else 23489))))

private def key2b19 (v : ℕ) : ℕ :=
  (if v < 1495840 then
    (if v < 1465515 then
      (if v < 1449590 then (if v < 1449173 then 23553 else 23617)
      else (if v < 1463308 then 23681 else 23745))
    else
      (if v < 1481015 then (if v < 1479443 then 23809 else 23873)
      else (if v < 1494703 then 23937 else 24001)))
  else
    (if v < 1526723 then
      (if v < 1511213 then (if v < 1510990 then 24065 else 24129)
      else (if v < 1525590 then 24193 else 24257))
    else
      (if v < 1543140 then (if v < 1540858 then 24321 else 24385)
      else (if v < 1558243 then 24449 else 24513))))

private def key2b20 (v : ℕ) : ℕ :=
  (if v < 1621533 then
    (if v < 1590013 then
      (if v < 1572965 then (if v < 1572878 then 24577 else 24641)
      else (if v < 1589115 then 24705 else 24769))
    else
      (if v < 1604273 then (if v < 1603465 then 24833 else 24897)
      else (if v < 1619515 then 24961 else 25025)))
  else
    (if v < 1651965 then
      (if v < 1637043 then (if v < 1635765 then 25089 else 25153)
      else (if v < 1651053 then 25217 else 25281))
    else
      (if v < 1665990 then (if v < 1665688 then 25345 else 25409)
      else (if v < 1681823 then 25473 else 25537))))

private def key2b21 (v : ℕ) : ℕ :=
  (if v < 1725605 then
    (if v < 1702137 then
      (if v < 1699083 then (if v < 1697765 then 25601 else 25665)
      else (if v < 1702012 then 25729 else 25797))
    else
      (if v < 1714390 then (if v < 1712718 then 26117 else 26433)
      else (if v < 1725095 then 26497 else 26561)))
  else
    (if v < 1726855 then
      (if v < 1726230 then (if v < 1725720 then 26625 else 26689)
      else (if v < 1726345 then 26753 else 26817))
    else
      (if v < 1727480 then (if v < 1726970 then 26881 else 26945)
      else (if v < 1727595 then 27009 else 27073))))

private def key2b22 (v : ℕ) : ℕ :=
  (if v < 1777890 then
    (if v < 1744740 then
      (if v < 1729715 then (if v < 1729228 then 27137 else 27201)
      else (if v < 1744488 then 27265 else 27329))
    else
      (if v < 1762498 then (if v < 1761715 then 27393 else 27457)
      else (if v < 1776633 then 27521 else 27585)))
  else
    (if v < 1791765 then
      (if v < 1780262 then (if v < 1780012 then 27649 else 27717)
      else (if v < 1791518 then 28037 else 28353))
    else
      (if v < 1803665 then (if v < 1803260 then 28417 else 28481)
      else (if v < 1803885 then 28545 else 28609))))

private def key2b23 (v : ℕ) : ℕ :=
  (if v < 1809340 then
    (if v < 1805540 then
      (if v < 1804915 then (if v < 1804510 then 28673 else 28737)
      else (if v < 1805135 then 28801 else 28865))
    else
      (if v < 1806165 then (if v < 1805760 then 28929 else 28993)
      else (if v < 1807403 then 29057 else 29121)))
  else
    (if v < 1840048 then
      (if v < 1823288 then (if v < 1822240 then 29185 else 29249)
      else (if v < 1838965 then 29313 else 29377))
    else
      (if v < 1854183 then (if v < 1853640 then 29441 else 29505)
      else (if v < 1870318 then 29569 else 29633))))

private def key2b24 (v : ℕ) : ℕ :=
  (if v < 1931733 then
    (if v < 1902088 then
      (if v < 1885578 then (if v < 1884590 then 29697 else 29761)
      else (if v < 1901615 then 29825 else 29889))
    else
      (if v < 1918090 then (if v < 1917598 then 29953 else 30017)
      else (if v < 1931265 then 30081 else 30145)))
  else
    (if v < 1964840 then
      (if v < 1949118 then (if v < 1949015 then 30209 else 30273)
      else (if v < 1963753 then 30337 else 30401))
    else
      (if v < 1980888 then (if v < 1979740 then 30465 else 30529)
      else (if v < 1995148 then 30593 else 30657))))

private def key2b25 (v : ℕ) : ℕ :=
  (if v < 2056615 then
    (if v < 2027918 then
      (if v < 2012408 then (if v < 2010765 then 30721 else 30785)
      else (if v < 2025765 then 30849 else 30913))
    else
      (if v < 2041928 then (if v < 2040715 then 30977 else 31041)
      else (if v < 2056563 then 31105 else 31169)))
  else
    (if v < 2089958 then
      (if v < 2072698 then (if v < 2072590 then 31233 else 31297)
      else (if v < 2089015 then 31361 else 31425))
    else
      (if v < 2093262 then (if v < 2091512 then 31489 else 31557)
      else (if v < 2103593 then 31877 else 32193))))

private def key2b26 (v : ℕ) : ℕ :=
  (if v < 2118120 then
    (if v < 2116870 then
      (if v < 2116245 then (if v < 2116205 then 32257 else 32321)
      else (if v < 2116830 then 32385 else 32449))
    else
      (if v < 2117495 then (if v < 2117455 then 32513 else 32577)
      else (if v < 2118080 then 32641 else 32705)))
  else
    (if v < 2121590 then
      (if v < 2118745 then (if v < 2118705 then 32769 else 32833)
      else (if v < 2120103 then 32897 else 32961))
    else
      (if v < 2135365 then (if v < 2135363 then 33025 else 33089)
      else (if v < 2150248 then 33153 else 33217))))

private def key2b27 (v : ℕ) : ℕ :=
  (if v < 2194185 then
    (if v < 2170887 then
      (if v < 2167508 then (if v < 2166015 then 33281 else 33345)
      else (if v < 2170012 then 33409 else 33477))
    else
      (if v < 2182393 then (if v < 2181765 then 33797 else 34113)
      else (if v < 2193865 then 34177 else 34241)))
  else
    (if v < 2195435 then
      (if v < 2194810 then (if v < 2194490 then 34305 else 34369)
      else (if v < 2195115 then 34433 else 34497))
    else
      (if v < 2196060 then (if v < 2195740 then 34561 else 34625)
      else (if v < 2196365 then 34689 else 34753))))

private def key2b28 (v : ℕ) : ℕ :=
  (if v < 2245058 then
    (if v < 2214163 then
      (if v < 2198278 then (if v < 2198090 then 34817 else 34881)
      else (if v < 2212865 then 34945 else 35009))
    else
      (if v < 2230923 then (if v < 2228340 then 35073 else 35137)
      else (if v < 2244890 then 35201 else 35265)))
  else
    (if v < 2276465 then
      (if v < 2261193 then (if v < 2261015 then 35329 else 35393)
      else (if v < 2276453 then 35457 else 35521))
    else
      (if v < 2292963 then (if v < 2292240 then 35585 else 35649)
      else (if v < 2307465 then 35713 else 35777))))

private def key2b29 (v : ℕ) : ℕ :=
  (if v < 2371763 then
    (if v < 2339993 then
      (if v < 2322608 then (if v < 2322515 then 35841 else 35905)
      else (if v < 2339015 then 35969 else 36033))
    else
      (if v < 2354628 then (if v < 2353590 then 36097 else 36161)
      else (if v < 2370365 then 36225 else 36289)))
  else
    (if v < 2402015 then
      (if v < 2386023 then (if v < 2385340 then 36353 else 36417)
      else (if v < 2400158 then 36481 else 36545))
    else
      (if v < 2415765 then (if v < 2415668 then 36609 else 36673)
      else (if v < 2432590 then 36737 else 36801))))

private def key2b30 (v : ℕ) : ℕ :=
  (if v < 2484012 then
    (if v < 2465090 then
      (if v < 2447438 then (if v < 2447240 then 36865 else 36929)
      else (if v < 2463573 then 36993 else 37057))
    else
      (if v < 2480833 then (if v < 2480265 then 37121 else 37185)
      else (if v < 2481387 then 37249 else 37317)))
  else
    (if v < 2506680 then
      (if v < 2494468 then (if v < 2494390 then 37637 else 37953)
      else (if v < 2506270 then 38017 else 38081))
    else
      (if v < 2507305 then (if v < 2506895 then 38145 else 38209)
      else (if v < 2507520 then 38273 else 38337))))

private def key2b31 (v : ℕ) : ℕ :=
  (if v < 2526238 then
    (if v < 2509180 then
      (if v < 2508555 then (if v < 2508145 then 38401 else 38465)
      else (if v < 2508770 then 38529 else 38593))
    else
      (if v < 2510978 then (if v < 2510340 then 38657 else 38721)
      else (if v < 2525990 then 38785 else 38849)))
  else
    (if v < 2558383 then
      (if v < 2543590 then (if v < 2541123 then 38913 else 38977)
      else (if v < 2557265 then 39041 else 39105))
    else
      (if v < 2561512 then (if v < 2560012 then 39169 else 39237)
      else (if v < 2573268 then 39557 else 39873))))

private def key2b32 (v : ℕ) : ℕ :=
  (if v < 2586815 then
    (if v < 2585565 then
      (if v < 2584940 then (if v < 2584860 then 39937 else 40001)
      else (if v < 2585485 then 40065 else 40129))
    else
      (if v < 2586190 then (if v < 2586110 then 40193 else 40257)
      else (if v < 2586735 then 40321 else 40385)))
  else
    (if v < 2589965 then
      (if v < 2587440 then (if v < 2587360 then 40449 else 40513)
      else (if v < 2589153 then 40577 else 40641))
    else
      (if v < 2605038 then (if v < 2603490 then 40705 else 40769)
      else (if v < 2620840 then 40833 else 40897))))

private def key2b33 (v : ℕ) : ℕ :=
  (if v < 2683838 then
    (if v < 2652068 then
      (if v < 2636140 then (if v < 2635933 then 40961 else 41025)
      else (if v < 2651015 then 41089 else 41153))
    else
      (if v < 2668340 then (if v < 2667328 then 41217 else 41281)
      else (if v < 2682865 then 41345 else 41409)))
  else
    (if v < 2713765 then
      (if v < 2699965 then (if v < 2699348 then 41473 else 41537)
      else (if v < 2713483 then 41601 else 41665))
    else
      (if v < 2730868 then (if v < 2729015 then 41729 else 41793)
      else (if v < 2745465 then 41857 else 41921))))

private def key2b34 (v : ℕ) : ℕ :=
  (if v < 2808890 then
    (if v < 2777840 then
      (if v < 2760990 then (if v < 2759513 then 41985 else 42049)
      else (if v < 2776898 then 42113 else 42177))
    else
      (if v < 2793265 then (if v < 2791033 then 42241 else 42305)
      else (if v < 2806543 then 42369 else 42433)))
  else
    (if v < 2838313 then
      (if v < 2824465 then (if v < 2823678 then 42497 else 42561)
      else (if v < 2837865 then 42625 else 42689))
    else
      (if v < 2854465 then (if v < 2854448 then 42753 else 42817)
      else (if v < 2871515 then 42881 else 42945))))

private def key2b35 (v : ℕ) : ℕ :=
  (if v < 2897670 then
    (if v < 2885343 then
      (if v < 2873387 then (if v < 2872637 then 43009 else 43077)
      else (if v < 2884390 then 43397 else 43713))
    else
      (if v < 2897045 then (if v < 2897030 then 43777 else 43841)
      else (if v < 2897655 then 43905 else 43969)))
  else
    (if v < 2898920 then
      (if v < 2898295 then (if v < 2898280 then 44033 else 44097)
      else (if v < 2898905 then 44161 else 44225))
    else
      (if v < 2899545 then (if v < 2899530 then 44289 else 44353)
      else (if v < 2901853 then 44417 else 44481))))

private def key2b36 (v : ℕ) : ℕ :=
  (if v < 2952137 then
    (if v < 2932965 then
      (if v < 2917113 then (if v < 2916615 then 44545 else 44609)
      else (if v < 2931998 then 44673 else 44737))
    else
      (if v < 2949258 then (if v < 2948515 then 44801 else 44865)
      else (if v < 2950012 then 44929 else 44997)))
  else
    (if v < 2975285 then
      (if v < 2964890 then (if v < 2964143 then 45317 else 45633)
      else (if v < 2975015 then 45697 else 45761))
    else
      (if v < 2975910 then (if v < 2975640 then 45825 else 45889)
      else (if v < 2976265 then 45953 else 46017))))

private def key2b37 (v : ℕ) : ℕ :=
  (if v < 2995913 then
    (if v < 2977785 then
      (if v < 2977160 then (if v < 2976890 then 46081 else 46145)
      else (if v < 2977515 then 46209 else 46273))
    else
      (if v < 2980028 then (if v < 2978715 then 46337 else 46401)
      else (if v < 2994115 then 46465 else 46529)))
  else
    (if v < 3027390 then
      (if v < 3010215 then (if v < 3009548 then 46593 else 46657)
      else (if v < 3026808 then 46721 else 46785))
    else
      (if v < 3042943 then (if v < 3041015 then 46849 else 46913)
      else (if v < 3057090 then 46977 else 47041))))

private def key2b38 (v : ℕ) : ℕ :=
  (if v < 3121743 then
    (if v < 3090223 then
      (if v < 3074713 then (if v < 3073490 then 47105 else 47169)
      else (if v < 3089340 then 47233 else 47297))
    else
      (if v < 3105015 then (if v < 3104358 then 47361 else 47425)
      else (if v < 3119015 then 47489 else 47553)))
  else
    (if v < 3151615 then
      (if v < 3137340 then (if v < 3136378 then 47617 else 47681)
      else (if v < 3150388 then 47745 else 47809))
    else
      (if v < 3167773 then (if v < 3167215 then 47873 else 47937)
      else (if v < 3181390 then 48001 else 48065))))

private def key2b39 (v : ℕ) : ℕ :=
  (if v < 3245323 then
    (if v < 3214553 then
      (if v < 3198890 then (if v < 3197418 then 48129 else 48193)
      else (if v < 3213215 then 48257 else 48321))
    else
      (if v < 3229188 then (if v < 3228490 then 48385 else 48449)
      else (if v < 3243840 then 48513 else 48577)))
  else
    (if v < 3263887 then
      (if v < 3259640 then (if v < 3259458 then 48641 else 48705)
      else (if v < 3262762 then 48769 else 48837))
    else
      (if v < 3277515 then (if v < 3276218 then 49157 else 49473)
      else (if v < 3287880 then 49537 else 49601))))

private def key2b40 (v : ℕ) : ℕ :=
  (if v < 3290445 then
    (if v < 3289195 then
      (if v < 3288570 then (if v < 3288505 then 49665 else 49729)
      else (if v < 3289130 then 49793 else 49857))
    else
      (if v < 3289820 then (if v < 3289755 then 49921 else 49985)
      else (if v < 3290380 then 50049 else 50113)))
  else
    (if v < 3307988 then
      (if v < 3292728 then (if v < 3290965 then 50177 else 50241)
      else (if v < 3307240 then 50305 else 50369))
    else
      (if v < 3322873 then (if v < 3322340 then 50433 else 50497)
      else (if v < 3339765 then 50561 else 50625))))

private def key2b41 (v : ℕ) : ℕ :=
  (if v < 3366710 then
    (if v < 3355018 then
      (if v < 3343137 then (if v < 3342762 then 50689 else 50757)
      else (if v < 3354890 then 51077 else 51393))
    else
      (if v < 3366085 then (if v < 3365965 then 51457 else 51521)
      else (if v < 3366590 then 51585 else 51649)))
  else
    (if v < 3367960 then
      (if v < 3367335 then (if v < 3367215 then 51713 else 51777)
      else (if v < 3367840 then 51841 else 51905))
    else
      (if v < 3368585 then (if v < 3368465 then 51969 else 52033)
      else (if v < 3370590 then 52097 else 52161))))

private def key2b42 (v : ℕ) : ℕ :=
  (if v < 3434140 then
    (if v < 3402715 then
      (if v < 3386788 then (if v < 3384740 then 52225 else 52289)
      else (if v < 3400423 then 52353 else 52417))
    else
      (if v < 3418640 then (if v < 3417683 then 52481 else 52545)
      else (if v < 3433818 then 52609 else 52673)))
  else
    (if v < 3465588 then
      (if v < 3449078 then (if v < 3448965 then 52737 else 52801)
      else (if v < 3464115 then 52865 else 52929))
    else
      (if v < 3481098 then (if v < 3478715 then 52993 else 53057)
      else (if v < 3495233 then 53121 else 53185))))

private def key2b43 (v : ℕ) : ℕ :=
  (if v < 3558648 then
    (if v < 3527253 then
      (if v < 3512140 then (if v < 3509493 then 53249 else 53313)
      else (if v < 3526090 then 53377 else 53441))
    else
      (if v < 3542240 then (if v < 3541263 then 53505 else 53569)
      else (if v < 3556590 then 53633 else 53697)))
  else
    (if v < 3588890 then
      (if v < 3572783 then (if v < 3572640 then 53761 else 53825)
      else (if v < 3588293 then 53889 else 53953))
    else
      (if v < 3605428 then (if v < 3605090 then 54017 else 54081)
      else (if v < 3619115 then 54145 else 54209))))

private def key2b44 (v : ℕ) : ℕ :=
  (if v < 3667515 then
    (if v < 3650890 then
      (if v < 3636340 then (if v < 3636198 then 54273 else 54337)
      else (if v < 3650333 then 54401 else 54465))
    else
      (if v < 3655262 then (if v < 3655137 then 54529 else 54597)
      else (if v < 3667093 then 54917 else 55233)))
  else
    (if v < 3679230 then
      (if v < 3678605 then (if v < 3678345 then 55297 else 55361)
      else (if v < 3678970 then 55425 else 55489))
    else
      (if v < 3679855 then (if v < 3679595 then 55553 else 55617)
      else (if v < 3680220 then 55681 else 55745))))

private def key2b45 (v : ℕ) : ℕ :=
  (if v < 3714840 then
    (if v < 3683603 then
      (if v < 3681105 then (if v < 3680845 then 55809 else 55873)
      else (if v < 3682840 then 55937 else 56001))
    else
      (if v < 3698863 then (if v < 3697865 then 56065 else 56129)
      else (if v < 3713748 then 56193 else 56257)))
  else
    (if v < 3733387 then
      (if v < 3731015 then (if v < 3731008 then 56321 else 56385)
      else (if v < 3733137 then 56449 else 56517))
    else
      (if v < 3745893 then (if v < 3744890 then 56837 else 57153)
      else (if v < 3756540 then 57217 else 57281))))

private def key2b46 (v : ℕ) : ℕ :=
  (if v < 3759135 then
    (if v < 3757885 then
      (if v < 3757260 then (if v < 3757165 then 57345 else 57409)
      else (if v < 3757790 then 57473 else 57537))
    else
      (if v < 3758510 then (if v < 3758415 then 57601 else 57665)
      else (if v < 3759040 then 57729 else 57793)))
  else
    (if v < 3777663 then
      (if v < 3762465 then (if v < 3761778 then 57857 else 57921)
      else (if v < 3775365 then 57985 else 58049))
    else
      (if v < 3792090 then (if v < 3791298 then 58113 else 58177)
      else (if v < 3806765 then 58241 else 58305))))

private def key2b47 (v : ℕ) : ℕ :=
  (if v < 3871215 then
    (if v < 3839953 then
      (if v < 3824693 then (if v < 3824140 then 58369 else 58433)
      else (if v < 3837715 then 58497 else 58561))
    else
      (if v < 3854740 then (if v < 3853338 then 58625 else 58689)
      else (if v < 3868848 then 58753 else 58817)))
  else
    (if v < 3900368 then
      (if v < 3886108 then (if v < 3884390 then 58881 else 58945)
      else (if v < 3887512 then 59009 else 59122))
    else
      (if v < 3912525 then (if v < 3902140 then 62273 else 62337)
      else (if v < 3912600 then 62401 else 62465))))

private def key2b48 (v : ℕ) : ℕ :=
  (if v < 3913150 then
    (if v < 3912900 then
      (if v < 3912775 then (if v < 3912725 then 62529 else 62593)
      else (if v < 3912850 then 62657 else 62721))
    else
      (if v < 3913025 then (if v < 3912975 then 62785 else 62849)
      else (if v < 3913100 then 62913 else 62977)))
  else
    (if v < 3913400 then
      (if v < 3913275 then (if v < 3913225 then 63041 else 63105)
      else (if v < 3913350 then 63169 else 63233))
    else
      (if v < 3913525 then (if v < 3913475 then 63297 else 63361)
      else (if v < 3913600 then 63425 else 63489))))

private def key2b49 (v : ℕ) : ℕ :=
  (if v < 3914150 then
    (if v < 3913900 then
      (if v < 3913775 then (if v < 3913725 then 63553 else 63617)
      else (if v < 3913850 then 63681 else 63745))
    else
      (if v < 3914025 then (if v < 3913975 then 63809 else 63873)
      else (if v < 3914100 then 63937 else 64001)))
  else
    (if v < 3914400 then
      (if v < 3914275 then (if v < 3914225 then 64065 else 64129)
      else (if v < 3914350 then 64193 else 64257))
    else
      (if v < 3914525 then (if v < 3914475 then 64321 else 64385)
      else (if v < 3914600 then 64449 else 64513))))

private def key2b50 (v : ℕ) : ℕ :=
  (if v < 3915150 then
    (if v < 3914900 then
      (if v < 3914775 then (if v < 3914725 then 64577 else 64641)
      else (if v < 3914850 then 64705 else 64769))
    else
      (if v < 3915025 then (if v < 3914975 then 64833 else 64897)
      else (if v < 3915100 then 64961 else 65025)))
  else
    (if v < 3915400 then
      (if v < 3915275 then (if v < 3915225 then 65089 else 65153)
      else (if v < 3915350 then 65217 else 65281))
    else
      (if v < 3915525 then (if v < 3915475 then 65345 else 65409)
      else (if v < 3915600 then 65473 else 65537))))

private def key2b51 (v : ℕ) : ℕ :=
  (if v < 3978890 then
    (if v < 3949090 then
      (if v < 3932138 then (if v < 3918128 then 65601 else 65665)
      else (if v < 3932865 then 65729 else 65793))
    else
      (if v < 3963658 then (if v < 3949523 then 65857 else 65921)
      else (if v < 3963890 then 65985 else 66049)))
  else
    (if v < 4009740 then
      (if v < 3993840 then (if v < 3979168 then 66113 else 66177)
      else (if v < 3996303 then 66241 else 66305))
    else
      (if v < 4025715 then (if v < 4010938 then 66369 else 66433)
      else (if v < 4027073 then 66497 else 66561))))

private def key2b52 (v : ℕ) : ℕ :=
  (if v < 4069495 then
    (if v < 4057515 then
      (if v < 4044637 then (if v < 4042140 then 66625 else 66689)
      else (if v < 4046387 then 66757 else 67077))
    else
      (if v < 4068870 then (if v < 4057968 then 67393 else 67457)
      else (if v < 4069205 then 67521 else 67585)))
  else
    (if v < 4070745 then
      (if v < 4070120 then (if v < 4069830 then 67649 else 67713)
      else (if v < 4070455 then 67777 else 67841))
    else
      (if v < 4071370 then (if v < 4071080 then 67905 else 67969)
      else (if v < 4071705 then 68033 else 68097))))

private def key2b53 (v : ℕ) : ℕ :=
  (if v < 4123137 then
    (if v < 4104215 then
      (if v < 4088490 then (if v < 4074715 then 68161 else 68225)
      else (if v < 4089738 then 68289 else 68353))
    else
      (if v < 4118758 then (if v < 4104623 then 68417 else 68481)
      else (if v < 4119140 then 68545 else 68609)))
  else
    (if v < 4146935 then
      (if v < 4134890 then (if v < 4124012 then 68677 else 68997)
      else (if v < 4136768 then 69313 else 69377))
    else
      (if v < 4147560 then (if v < 4147365 then 69441 else 69505)
      else (if v < 4147990 then 69569 else 69633))))

private def key2b54 (v : ℕ) : ℕ :=
  (if v < 4165990 then
    (if v < 4149435 then
      (if v < 4148810 then (if v < 4148615 then 69697 else 69761)
      else (if v < 4149240 then 69825 else 69889))
    else
      (if v < 4151215 then (if v < 4149865 then 69953 else 70017)
      else (if v < 4152653 then 70081 else 70145)))
  else
    (if v < 4198015 then
      (if v < 4181465 then (if v < 4168538 then 70209 else 70273)
      else (if v < 4182173 then 70337 else 70401))
    else
      (if v < 4214140 then (if v < 4199433 then 70465 else 70529)
      else (if v < 4215568 then 70593 else 70657))))

private def key2b55 (v : ℕ) : ℕ :=
  (if v < 4291243 then
    (if v < 4259723 then
      (if v < 4244213 then (if v < 4230828 then 70721 else 70785)
      else (if v < 4245365 then 70849 else 70913))
    else
      (if v < 4275640 then (if v < 4260590 then 70977 else 71041)
      else (if v < 4276983 then 71105 else 71169)))
  else
    (if v < 4323013 then
      (if v < 4306715 then (if v < 4292140 then 71233 else 71297)
      else (if v < 4309003 then 71361 else 71425))
    else
      (if v < 4338465 then (if v < 4323490 then 71489 else 71553)
      else (if v < 4340398 then 71617 else 71681))))

private def key2b56 (v : ℕ) : ℕ :=
  (if v < 4417948 then
    (if v < 4385715 then
      (if v < 4368890 then (if v < 4355140 then 71745 else 71809)
      else (if v < 4370043 then 71873 else 71937))
    else
      (if v < 4400365 then (if v < 4387178 then 72001 else 72065)
      else (if v < 4401813 then 72129 else 72193)))
  else
    (if v < 4434512 then
      (if v < 4432083 then (if v < 4418215 then 72257 else 72321)
      else (if v < 4433390 then 72385 else 72449))
    else
      (if v < 4447515 then (if v < 4437137 then 72517 else 72837)
      else (if v < 4448843 then 73153 else 73217))))

private def key2b57 (v : ℕ) : ℕ :=
  (if v < 4462020 then
    (if v < 4460770 then
      (if v < 4460145 then (if v < 4459680 then 73281 else 73345)
      else (if v < 4460305 then 73409 else 73473))
    else
      (if v < 4461395 then (if v < 4460930 then 73537 else 73601)
      else (if v < 4461555 then 73665 else 73729)))
  else
    (if v < 4479115 then
      (if v < 4463465 then (if v < 4462180 then 73793 else 73857)
      else (if v < 4465353 then 73921 else 73985))
    else
      (if v < 4495498 then (if v < 4480613 then 74049 else 74113)
      else (if v < 4496715 then 74177 else 74241))))

private def key2b58 (v : ℕ) : ℕ :=
  (if v < 4538235 then
    (if v < 4527643 then
      (if v < 4513137 then (if v < 4510390 then 74305 else 74369)
      else (if v < 4514637 then 74437 else 74757))
    else
      (if v < 4537610 then (if v < 4528015 then 75073 else 75137)
      else (if v < 4537815 then 75201 else 75265)))
  else
    (if v < 4539485 then
      (if v < 4538860 then (if v < 4538440 then 75329 else 75393)
      else (if v < 4539065 then 75457 else 75521))
    else
      (if v < 4540110 then (if v < 4539690 then 75585 else 75649)
      else (if v < 4540315 then 75713 else 75777))))

private def key2b59 (v : ℕ) : ℕ :=
  (if v < 4603318 then
    (if v < 4573048 then
      (if v < 4556288 then (if v < 4543528 then 75841 else 75905)
      else (if v < 4556615 then 75969 else 76033))
    else
      (if v < 4589265 then (if v < 4573965 then 76097 else 76161)
      else (if v < 4590308 then 76225 else 76289)))
  else
    (if v < 4635088 then
      (if v < 4621465 then (if v < 4604140 then 76353 else 76417)
      else (if v < 4621703 then 76481 else 76545))
    else
      (if v < 4650598 then (if v < 4635990 then 76609 else 76673)
      else (if v < 4653090 then 76737 else 76801))))

private def key2b60 (v : ℕ) : ℕ :=
  (if v < 4728148 then
    (if v < 4698590 then
      (if v < 4682118 then (if v < 4667858 then 76865 else 76929)
      else (if v < 4682140 then 76993 else 77057))
    else
      (if v < 4713888 then (if v < 4699878 then 77121 else 77185)
      else (if v < 4714115 then 77249 else 77313)))
  else
    (if v < 4760918 then
      (if v < 4745408 then (if v < 4730965 then 77377 else 77441)
      else (if v < 4746390 then 77505 else 77569))
    else
      (if v < 4777590 then (if v < 4762015 then 77633 else 77697)
      else (if v < 4778053 then 77761 else 77825))))

private def key2b61 (v : ℕ) : ℕ :=
  (if v < 4837515 then
    (if v < 4822958 then
      (if v < 4807590 then (if v < 4792688 then 77889 else 77953)
      else (if v < 4808823 then 78017 else 78081))
    else
      (if v < 4825762 then (if v < 4824640 then 78145 else 78209)
      else (if v < 4826512 then 78277 else 78597)))
  else
    (if v < 4850655 then
      (if v < 4850030 then (if v < 4839718 then 78913 else 78977)
      else (if v < 4850295 then 79041 else 79105))
    else
      (if v < 4851280 then (if v < 4850920 then 79169 else 79233)
      else (if v < 4851545 then 79297 else 79361))))

private def key2b62 (v : ℕ) : ℕ :=
  (if v < 4886090 then
    (if v < 4855340 then
      (if v < 4852530 then (if v < 4852170 then 79425 else 79489)
      else (if v < 4852795 then 79553 else 79617))
    else
      (if v < 4869740 then (if v < 4856228 then 79681 else 79745)
      else (if v < 4871488 then 79809 else 79873)))
  else
    (if v < 4903137 then
      (if v < 4900508 then (if v < 4886373 then 79937 else 80001)
      else (if v < 4901640 then 80065 else 80129))
    else
      (if v < 4918015 then (if v < 4905262 then 80197 else 80517)
      else (if v < 4918518 then 80833 else 80897))))

private def key2b63 (v : ℕ) : ℕ :=
  (if v < 4931015 then
    (if v < 4929765 then
      (if v < 4929140 then (if v < 4928660 then 80961 else 81025)
      else (if v < 4929285 then 81089 else 81153))
    else
      (if v < 4930390 then (if v < 4929910 then 81217 else 81281)
      else (if v < 4930535 then 81345 else 81409)))
  else
    (if v < 4947163 then
      (if v < 4931278 then (if v < 4931160 then 81473 else 81537)
      else (if v < 4931840 then 81601 else 81665))
    else
      (if v < 4963340 then (if v < 4947240 then 81729 else 81793)
      else (if v < 4963923 then 81857 else 81921))))

private def key2b64 (v : ℕ) : ℕ :=
  (if v < 5041473 then
    (if v < 5009453 then
      (if v < 4994140 then (if v < 4981183 then 81985 else 82049)
      else (if v < 4994193 then 82113 else 82177))
    else
      (if v < 5025963 then (if v < 5010215 then 82241 else 82305)
      else (if v < 5026615 then 82369 else 82433)))
  else
    (if v < 5072140 then
      (if v < 5058140 then (if v < 5042465 then 82497 else 82561)
      else (if v < 5058733 then 82625 else 82689))
    else
      (if v < 5087628 then (if v < 5072993 then 82753 else 82817)
      else (if v < 5090465 then 82881 else 82945))))

private def key2b65 (v : ℕ) : ℕ :=
  (if v < 5165803 then
    (if v < 5134515 then
      (if v < 5119023 then (if v < 5104763 then 83009 else 83073)
      else (if v < 5120340 then 83137 else 83201))
    else
      (if v < 5151793 then (if v < 5136283 then 83265 else 83329)
      else (if v < 5152015 then 83393 else 83457)))
  else
    (if v < 5196965 then
      (if v < 5181615 then (if v < 5166340 then 83521 else 83585)
      else (if v < 5183563 then 83649 else 83713))
    else
      (if v < 5212765 then (if v < 5199698 then 83777 else 83841)
      else (if v < 5213833 then 83905 else 83969))))

private def key2b66 (v : ℕ) : ℕ :=
  (if v < 5242130 then
    (if v < 5240880 then
      (if v < 5230593 then (if v < 5217012 then 84037 else 84357)
      else (if v < 5230640 then 84673 else 84737))
    else
      (if v < 5241505 then (if v < 5241195 then 84801 else 84865)
      else (if v < 5241820 then 84929 else 84993)))
  else
    (if v < 5243380 then
      (if v < 5242755 then (if v < 5242445 then 85057 else 85121)
      else (if v < 5243070 then 85185 else 85249))
    else
      (if v < 5243978 then (if v < 5243695 then 85313 else 85377)
      else (if v < 5244090 then 85441 else 85505))))

private def key2b67 (v : ℕ) : ℕ :=
  (if v < 5306268 then
    (if v < 5291383 then
      (if v < 5275465 then (if v < 5262363 then 85569 else 85633)
      else (if v < 5277248 then 85697 else 85761))
    else
      (if v < 5295887 then (if v < 5292890 then 85825 else 85889)
      else (if v < 5296262 then 85957 else 86277)))
  else
    (if v < 5319460 then
      (if v < 5318835 then (if v < 5308015 then 86593 else 86657)
      else (if v < 5318840 then 86721 else 86785))
    else
      (if v < 5320085 then (if v < 5319465 then 86849 else 86913)
      else (if v < 5320090 then 86977 else 87041))))

private def key2b68 (v : ℕ) : ℕ :=
  (if v < 5354798 then
    (if v < 5322153 then
      (if v < 5321335 then (if v < 5320715 then 87105 else 87169)
      else (if v < 5321340 then 87233 else 87297))
    else
      (if v < 5337865 then (if v < 5323715 then 87361 else 87425)
      else (if v < 5338038 then 87489 else 87553)))
  else
    (if v < 5385068 then
      (if v < 5368933 then (if v < 5355840 then 87617 else 87681)
      else (if v < 5371765 then 87745 else 87809))
    else
      (if v < 5400328 then (if v < 5387265 then 87873 else 87937)
      else (if v < 5402090 then 88001 else 88065))))

private def key2b69 (v : ℕ) : ℕ :=
  (if v < 5478503 then
    (if v < 5449390 then
      (if v < 5431840 then (if v < 5417240 then 88129 else 88193)
      else (if v < 5432348 then 88257 else 88321))
    else
      (if v < 5463868 then (if v < 5449608 then 88385 else 88449)
      else (if v < 5465265 then 88513 else 88577)))
  else
    (if v < 5509715 then
      (if v < 5495365 then (if v < 5479215 then 88641 else 88705)
      else (if v < 5495638 then 88769 else 88833))
    else
      (if v < 5525765 then (if v < 5509898 then 88897 else 88961)
      else (if v < 5527158 then 89025 else 89089))))

private def key2b70 (v : ℕ) : ℕ :=
  (if v < 5604015 then
    (if v < 5572240 then
      (if v < 5556678 then (if v < 5542668 then 89153 else 89217)
      else (if v < 5558215 then 89281 else 89345))
    else
      (if v < 5589465 then (if v < 5574438 then 89409 else 89473)
      else (if v < 5590573 then 89537 else 89601)))
  else
    (if v < 5620640 then
      (if v < 5608262 then (if v < 5604708 then 89665 else 89729)
      else (if v < 5608387 then 89797 else 90117))
    else
      (if v < 5631595 then (if v < 5621468 then 90433 else 90497)
      else (if v < 5631605 then 90561 else 90625))))

private def key2b71 (v : ℕ) : ℕ :=
  (if v < 5634853 then
    (if v < 5633470 then
      (if v < 5632845 then (if v < 5632230 then 90689 else 90753)
      else (if v < 5632855 then 90817 else 90881))
    else
      (if v < 5634095 then (if v < 5633480 then 90945 else 91009)
      else (if v < 5634105 then 91073 else 91137)))
  else
    (if v < 5667965 then
      (if v < 5650113 then (if v < 5635965 then 91201 else 91265)
      else (if v < 5650990 then 91329 else 91393))
    else
      (if v < 5682258 then (if v < 5668123 then 91457 else 91521)
      else (if v < 5684140 then 91585 else 91649))))

private def key2b72 (v : ℕ) : ℕ :=
  (if v < 5710635 then
    (if v < 5709385 then
      (if v < 5697143 then (if v < 5686512 then 91717 else 92037)
      else (if v < 5698015 then 92353 else 92417))
    else
      (if v < 5710010 then (if v < 5709415 then 92481 else 92545)
      else (if v < 5710040 then 92609 else 92673)))
  else
    (if v < 5711885 then
      (if v < 5711260 then (if v < 5710665 then 92737 else 92801)
      else (if v < 5711290 then 92865 else 92929))
    else
      (if v < 5713028 then (if v < 5711915 then 92993 else 93057)
      else (if v < 5715590 then 93121 else 93185))))

private def key2b73 (v : ℕ) : ℕ :=
  (if v < 5790840 then
    (if v < 5759808 then
      (if v < 5745215 then (if v < 5728913 then 93249 else 93313)
      else (if v < 5745673 then 93377 else 93441))
    else
      (if v < 5775943 then (if v < 5759890 then 93505 else 93569)
      else (if v < 5777265 then 93633 else 93697)))
  else
    (if v < 5823223 then
      (if v < 5807713 then (if v < 5791203 then 93761 else 93825)
      else (if v < 5807865 then 93889 else 93953))
    else
      (if v < 5837515 then (if v < 5824340 then 94017 else 94081)
      else (if v < 5840483 then 94145 else 94209))))

private def key2b74 (v : ℕ) : ℕ :=
  (if v < 5865950 then
    (if v < 5865700 then
      (if v < 5855265 then (if v < 5854743 then 94322 else 97473)
      else (if v < 5865675 then 97537 else 97601))
    else
      (if v < 5865825 then (if v < 5865800 then 97665 else 97729)
      else (if v < 5865925 then 97793 else 97857)))
  else
    (if v < 5866200 then
      (if v < 5866075 then (if v < 5866050 then 97921 else 97985)
      else (if v < 5866175 then 98049 else 98113))
    else
      (if v < 5866325 then (if v < 5866300 then 98177 else 98241)
      else (if v < 5866425 then 98305 else 98369))))

private def key2b75 (v : ℕ) : ℕ :=
  (if v < 5866950 then
    (if v < 5866700 then
      (if v < 5866575 then (if v < 5866550 then 98433 else 98497)
      else (if v < 5866675 then 98561 else 98625))
    else
      (if v < 5866825 then (if v < 5866800 then 98689 else 98753)
      else (if v < 5866925 then 98817 else 98881)))
  else
    (if v < 5867200 then
      (if v < 5867075 then (if v < 5867050 then 98945 else 99009)
      else (if v < 5867175 then 99073 else 99137))
    else
      (if v < 5867325 then (if v < 5867300 then 99201 else 99265)
      else (if v < 5867425 then 99329 else 99393))))

private def key2b76 (v : ℕ) : ℕ :=
  (if v < 5867950 then
    (if v < 5867700 then
      (if v < 5867575 then (if v < 5867550 then 99457 else 99521)
      else (if v < 5867675 then 99585 else 99649))
    else
      (if v < 5867825 then (if v < 5867800 then 99713 else 99777)
      else (if v < 5867925 then 99841 else 99905)))
  else
    (if v < 5868200 then
      (if v < 5868075 then (if v < 5868050 then 99969 else 100033)
      else (if v < 5868175 then 100097 else 100161))
    else
      (if v < 5868325 then (if v < 5868300 then 100225 else 100289)
      else (if v < 5868425 then 100353 else 100417))))

private def key2b77 (v : ℕ) : ℕ :=
  (if v < 5886513 then
    (if v < 5868700 then
      (if v < 5868575 then (if v < 5868550 then 100481 else 100545)
      else (if v < 5868675 then 100609 else 100673))
    else
      (if v < 5871090 then (if v < 5869378 then 100737 else 100801)
      else (if v < 5885990 then 100865 else 100929)))
  else
    (if v < 5918033 then
      (if v < 5902215 then (if v < 5900773 then 100993 else 101057)
      else (if v < 5917015 then 101121 else 101185))
    else
      (if v < 5933543 then (if v < 5932015 then 101249 else 101313)
      else (if v < 5946965 then 101377 else 101441))))

private def key2b78 (v : ℕ) : ℕ :=
  (if v < 5999512 then
    (if v < 5978840 then
      (if v < 5965313 then (if v < 5962865 then 101505 else 101569)
      else (if v < 5978323 then 101633 else 101697))
    else
      (if v < 5995583 then (if v < 5995265 then 101761 else 101825)
      else (if v < 5997762 then 101889 else 101957)))
  else
    (if v < 6022205 then
      (if v < 6012343 then (if v < 6010640 then 102277 else 102593)
      else (if v < 6022120 then 102657 else 102721))
    else
      (if v < 6022830 then (if v < 6022745 then 102785 else 102849)
      else (if v < 6023370 then 102913 else 102977))))

private def key2b79 (v : ℕ) : ℕ :=
  (if v < 6041615 then
    (if v < 6024705 then
      (if v < 6024080 then (if v < 6023995 then 103041 else 103105)
      else (if v < 6024620 then 103169 else 103233))
    else
      (if v < 6027840 then (if v < 6025728 then 103297 else 103361)
      else (if v < 6040988 then 103425 else 103489)))
  else
    (if v < 6073133 then
      (if v < 6058998 then (if v < 6057340 then 103553 else 103617)
      else (if v < 6072265 then 103681 else 103745))
    else
      (if v < 6077137 then (if v < 6076262 then 103809 else 103877)
      else (if v < 6088015 then 104197 else 104513))))

private def key2b80 (v : ℕ) : ℕ :=
  (if v < 6102185 then
    (if v < 6100935 then
      (if v < 6100310 then (if v < 6100240 then 104577 else 104641)
      else (if v < 6100865 then 104705 else 104769))
    else
      (if v < 6101560 then (if v < 6101490 then 104833 else 104897)
      else (if v < 6102115 then 104961 else 105025)))
  else
    (if v < 6104340 then
      (if v < 6102810 then (if v < 6102740 then 105089 else 105153)
      else (if v < 6103903 then 105217 else 105281))
    else
      (if v < 6119788 then (if v < 6119115 then 105345 else 105409)
      else (if v < 6134590 then 105473 else 105537))))

private def key2b81 (v : ℕ) : ℕ :=
  (if v < 6198588 then
    (if v < 6167265 then
      (if v < 6151140 then (if v < 6150683 then 105601 else 105665)
      else (if v < 6166818 then 105729 else 105793))
    else
      (if v < 6182715 then (if v < 6182078 then 105857 else 105921)
      else (if v < 6198490 then 105985 else 106049)))
  else
    (if v < 6228765 then
      (if v < 6214098 then (if v < 6213715 then 106113 else 106177)
      else (if v < 6228233 then 106241 else 106305))
    else
      (if v < 6245618 then (if v < 6245265 then 106369 else 106433)
      else (if v < 6259840 then 106497 else 106561))))

private def key2b82 (v : ℕ) : ℕ :=
  (if v < 6324418 then
    (if v < 6291648 then
      (if v < 6277388 then (if v < 6276615 then 106625 else 106689)
      else (if v < 6291590 then 106753 else 106817))
    else
      (if v < 6308908 then (if v < 6308265 then 106881 else 106945)
      else (if v < 6322015 then 107009 else 107073)))
  else
    (if v < 6356188 then
      (if v < 6338840 then (if v < 6338428 then 107137 else 107201)
      else (if v < 6353490 then 107265 else 107329))
    else
      (if v < 6371340 then (if v < 6369198 then 107393 else 107457)
      else (if v < 6386458 then 107521 else 107585))))

private def key2b83 (v : ℕ) : ℕ :=
  (if v < 6413395 then
    (if v < 6400640 then
      (if v < 6390262 then (if v < 6387637 then 107649 else 107717)
      else (if v < 6400093 then 108037 else 108353))
    else
      (if v < 6412770 then (if v < 6412680 then 108417 else 108481)
      else (if v < 6413305 then 108545 else 108609)))
  else
    (if v < 6414645 then
      (if v < 6414020 then (if v < 6413930 then 108673 else 108737)
      else (if v < 6414555 then 108801 else 108865))
    else
      (if v < 6415270 then (if v < 6415180 then 108929 else 108993)
      else (if v < 6416590 then 109057 else 109121))))

private def key2b84 (v : ℕ) : ℕ :=
  (if v < 6467762 then
    (if v < 6449873 then
      (if v < 6432240 then (if v < 6431863 then 109185 else 109249)
      else (if v < 6449840 then 109313 else 109377))
    else
      (if v < 6464008 then (if v < 6463515 then 109441 else 109505)
      else (if v < 6466262 then 109569 else 109637)))
  else
    (if v < 6490985 then
      (if v < 6481140 then (if v < 6478893 then 109957 else 110273)
      else (if v < 6490690 then 110337 else 110401))
    else
      (if v < 6491610 then (if v < 6491315 then 110465 else 110529)
      else (if v < 6491940 then 110593 else 110657))))

private def key2b85 (v : ℕ) : ℕ :=
  (if v < 6510663 then
    (if v < 6493485 then
      (if v < 6492860 then (if v < 6492565 then 110721 else 110785)
      else (if v < 6493190 then 110849 else 110913))
    else
      (if v < 6496215 then (if v < 6494778 then 110977 else 111041)
      else (if v < 6509740 then 111105 else 111169)))
  else
    (if v < 6542390 then
      (if v < 6527423 then (if v < 6527090 then 111233 else 111297)
      else (if v < 6541558 then 111361 else 111425))
    else
      (if v < 6557693 then (if v < 6557265 then 111489 else 111553)
      else (if v < 6572953 then 111617 else 111681))))

private def key2b86 (v : ℕ) : ℕ :=
  (if v < 6636493 then
    (if v < 6606215 then
      (if v < 6589463 then (if v < 6589115 then 111745 else 111809)
      else (if v < 6604973 then 111873 else 111937))
    else
      (if v < 6620015 then (if v < 6619108 then 112001 else 112065)
      else (if v < 6635265 then 112129 else 112193)))
  else
    (if v < 6668263 then
      (if v < 6651715 then (if v < 6651128 then 112257 else 112321)
      else (if v < 6667240 then 112385 else 112449))
    else
      (if v < 6684090 then (if v < 6682523 then 112513 else 112577)
      else (if v < 6699515 then 112641 else 112705))))

private def key2b87 (v : ℕ) : ℕ :=
  (if v < 6760715 then
    (if v < 6730715 then
      (if v < 6715293 then (if v < 6715140 then 112769 else 112833)
      else (if v < 6729303 then 112897 else 112961))
    else
      (if v < 6744115 then (if v < 6743938 then 113025 else 113089)
      else (if v < 6760073 then 113153 else 113217)))
  else
    (if v < 6779637 then
      (if v < 6777765 then (if v < 6777333 then 113281 else 113345)
      else (if v < 6778887 then 113409 else 113477))
    else
      (if v < 6790968 then (if v < 6790640 then 113797 else 114113)
      else (if v < 6803545 then 114177 else 114241))))

private def key2b88 (v : ℕ) : ℕ :=
  (if v < 6806155 then
    (if v < 6804905 then
      (if v < 6804280 then (if v < 6804170 then 114305 else 114369)
      else (if v < 6804795 then 114433 else 114497))
    else
      (if v < 6805530 then (if v < 6805420 then 114561 else 114625)
      else (if v < 6806045 then 114689 else 114753)))
  else
    (if v < 6822865 then
      (if v < 6808465 then (if v < 6807478 then 114817 else 114881)
      else (if v < 6822738 then 114945 else 115009))
    else
      (if v < 6839215 then (if v < 6837623 then 115073 else 115137)
      else (if v < 6854765 then 115201 else 115265))))

private def key2b89 (v : ℕ) : ℕ :=
  (if v < 6882035 then
    (if v < 6871140 then
      (if v < 6858387 then (if v < 6856262 then 115329 else 115397)
      else (if v < 6869768 then 115717 else 116033))
    else
      (if v < 6881410 then (if v < 6881390 then 116097 else 116161)
      else (if v < 6882015 then 116225 else 116289)))
  else
    (if v < 6883285 then
      (if v < 6882660 then (if v < 6882640 then 116353 else 116417)
      else (if v < 6883265 then 116481 else 116545))
    else
      (if v < 6883910 then (if v < 6883890 then 116609 else 116673)
      else (if v < 6884965 then 116737 else 116801))))

private def key2b90 (v : ℕ) : ℕ :=
  (if v < 6948568 then
    (if v < 6918298 then
      (if v < 6901538 then (if v < 6900365 then 116865 else 116929)
      else (if v < 6916465 then 116993 else 117057))
    else
      (if v < 6933640 then (if v < 6932433 then 117121 else 117185)
      else (if v < 6947265 then 117249 else 117313)))
  else
    (if v < 6980338 then
      (if v < 6963828 then (if v < 6963340 then 117377 else 117441)
      else (if v < 6979740 then 117505 else 117569))
    else
      (if v < 6995848 then (if v < 6995590 then 117633 else 117697)
      else (if v < 7009983 then 117761 else 117825))))

private def key2b91 (v : ℕ) : ℕ :=
  (if v < 7073465 then
    (if v < 7043590 then
      (if v < 7027368 then (if v < 7025265 then 117889 else 117953)
      else (if v < 7042003 then 118017 else 118081))
    else
      (if v < 7059138 then (if v < 7057865 then 118145 else 118209)
      else (if v < 7073398 then 118273 else 118337)))
  else
    (if v < 7106168 then
      (if v < 7087640 then (if v < 7087533 then 118401 else 118465)
      else (if v < 7105140 then 118529 else 118593))
    else
      (if v < 7120178 then (if v < 7119465 then 118657 else 118721)
      else (if v < 7134740 then 118785 else 118849))))

private def key2b92 (v : ℕ) : ℕ :=
  (if v < 7183765 then
    (if v < 7168208 then
      (if v < 7150948 then (if v < 7150090 then 118913 else 118977)
      else (if v < 7165890 then 119041 else 119105))
    else
      (if v < 7170137 then (if v < 7169012 then 119169 else 119237)
      else (if v < 7181843 then 119557 else 119873)))
  else
    (if v < 7194505 then
      (if v < 7193880 then (if v < 7193820 then 119937 else 120001)
      else (if v < 7194445 then 120065 else 120129))
    else
      (if v < 7195130 then (if v < 7195070 then 120193 else 120257)
      else (if v < 7195695 then 120321 else 120385))))

private def key2b93 (v : ℕ) : ℕ :=
  (if v < 7228590 then
    (if v < 7198353 then
      (if v < 7196380 then (if v < 7196320 then 120449 else 120513)
      else (if v < 7197215 then 120577 else 120641))
    else
      (if v < 7213613 then (if v < 7213490 then 120705 else 120769)
      else (if v < 7228498 then 120833 else 120897)))
  else
    (if v < 7249387 then
      (if v < 7246015 then (if v < 7245758 then 120961 else 121025)
      else (if v < 7249012 then 121089 else 121157))
    else
      (if v < 7261140 then (if v < 7260643 then 121477 else 121793)
      else (if v < 7272210 then 121857 else 121921))))

private def key2b94 (v : ℕ) : ℕ :=
  (if v < 7274840 then
    (if v < 7273590 then
      (if v < 7272965 then (if v < 7272835 then 121985 else 122049)
      else (if v < 7273460 then 122113 else 122177))
    else
      (if v < 7274215 then (if v < 7274085 then 122241 else 122305)
      else (if v < 7274710 then 122369 else 122433)))
  else
    (if v < 7292413 then
      (if v < 7276840 then (if v < 7276528 then 122497 else 122561)
      else (if v < 7290990 then 122625 else 122689))
    else
      (if v < 7309173 then (if v < 7308965 then 122753 else 122817)
      else (if v < 7323308 then 122881 else 122945))))

private def key2b95 (v : ℕ) : ℕ :=
  (if v < 7386723 then
    (if v < 7355215 then
      (if v < 7340390 then (if v < 7339443 then 123009 else 123073)
      else (if v < 7354703 then 123137 else 123201))
    else
      (if v < 7371213 then (if v < 7370365 then 123265 else 123329)
      else (if v < 7384965 then 123393 else 123457)))
  else
    (if v < 7418390 then
      (if v < 7402515 then (if v < 7400858 then 123521 else 123585)
      else (if v < 7418243 then 123649 else 123713))
    else
      (if v < 7432878 then (if v < 7432340 then 123777 else 123841)
      else (if v < 7446888 then 123905 else 123969))))

private def key2b96 (v : ℕ) : ℕ :=
  (if v < 7511340 then
    (if v < 7478890 then
      (if v < 7464273 then (if v < 7462840 then 124033 else 124097)
      else (if v < 7478408 then 124161 else 124225))
    else
      (if v < 7495140 then (if v < 7493918 then 124289 else 124353)
      else (if v < 7511053 then 124417 else 124481)))
  else
    (if v < 7542590 then
      (if v < 7525688 then (if v < 7525365 then 124545 else 124609)
      else (if v < 7541823 then 124673 else 124737))
    else
      (if v < 7559083 then (if v < 7557140 then 124801 else 124865)
      else (if v < 7561387 then 124929 else 124997))))

private def key2b97 (v : ℕ) : ℕ :=
  (if v < 7586095 then
    (if v < 7584845 then
      (if v < 7573765 then (if v < 7572718 then 125317 else 125633)
      else (if v < 7584605 then 125697 else 125761))
    else
      (if v < 7585470 then (if v < 7585230 then 125825 else 125889)
      else (if v < 7585855 then 125953 else 126017)))
  else
    (if v < 7587345 then
      (if v < 7586720 then (if v < 7586480 then 126081 else 126145)
      else (if v < 7587105 then 126209 else 126273))
    else
      (if v < 7589228 then (if v < 7589090 then 126337 else 126401)
      else (if v < 7604115 then 126465 else 126529))))

private def key2b98 (v : ℕ) : ℕ :=
  (if v < 7651518 then
    (if v < 7637265 then
      (if v < 7621090 then (if v < 7619373 then 126593 else 126657)
      else (if v < 7636633 then 126721 else 126785))
    else
      (if v < 7639637 then (if v < 7639387 then 126849 else 126917)
      else (if v < 7651140 then 127237 else 127553)))
  else
    (if v < 7663540 then
      (if v < 7662915 then (if v < 7662760 then 127617 else 127681)
      else (if v < 7663385 then 127745 else 127809))
    else
      (if v < 7664165 then (if v < 7664010 then 127873 else 127937)
      else (if v < 7664635 then 128001 else 128065))))

private def key2b99 (v : ℕ) : ℕ :=
  (if v < 7698340 then
    (if v < 7668715 then
      (if v < 7665415 then (if v < 7665260 then 128129 else 128193)
      else (if v < 7667403 then 128257 else 128321))
    else
      (if v < 7683288 then (if v < 7681615 then 128385 else 128449)
      else (if v < 7696923 then 128513 else 128577)))
  else
    (if v < 7730390 then
      (if v < 7714183 then (if v < 7713015 then 128641 else 128705)
      else (if v < 7730318 then 128769 else 128833))
    else
      (if v < 7745578 then (if v < 7743965 then 128897 else 128961)
      else (if v < 7760990 then 129025 else 129089))))

private def key2b100 (v : ℕ) : ℕ :=
  (if v < 7824215 then
    (if v < 7791733 then
      (if v < 7777598 then (if v < 7777465 then 129153 else 129217)
      else (if v < 7790640 then 129281 else 129345))
    else
      (if v < 7809118 then (if v < 7808390 then 129409 else 129473)
      else (if v < 7823753 then 129537 else 129601)))
  else
    (if v < 7855340 then
      (if v < 7839115 then (if v < 7837763 then 129665 else 129729)
      else (if v < 7855148 then 129793 else 129857))
    else
      (if v < 7870140 then (if v < 7869283 then 129921 else 129985)
      else (if v < 7884793 then 130049 else 130113))))

private def key2b101 (v : ℕ) : ℕ :=
  (if v < 7949958 then
    (if v < 7916563 then
      (if v < 7901928 then (if v < 7900090 then 130177 else 130241)
      else (if v < 7915990 then 130305 else 130369))
    else
      (if v < 7932698 then (if v < 7931965 then 130433 else 130497)
      else (if v < 7948390 then 130561 else 130625)))
  else
    (if v < 7963765 then
      (if v < 7952637 then (if v < 7950887 then 130689 else 130757)
      else (if v < 7963593 then 131077 else 131393))
    else
      (if v < 7975370 then (if v < 7975205 then 131457 else 131521)
      else (if v < 7975830 then 131585 else 131649))))

private def key2b102 (v : ℕ) : ℕ :=
  (if v < 7980965 then
    (if v < 7977245 then
      (if v < 7976620 then (if v < 7976455 then 131713 else 131777)
      else (if v < 7977080 then 131841 else 131905))
    else
      (if v < 7977870 then (if v < 7977705 then 131969 else 132033)
      else (if v < 7980103 then 132097 else 132161)))
  else
    (if v < 8010465 then
      (if v < 7995363 then (if v < 7994740 then 132225 else 132289)
      else (if v < 8010248 then 132353 else 132417))
    else
      (if v < 8027508 then (if v < 8025390 then 132481 else 132545)
      else (if v < 8029387 then 132609 else 132677))))

private def key2b103 (v : ℕ) : ℕ :=
  (if v < 8054990 then
    (if v < 8053740 then
      (if v < 8042393 then (if v < 8041140 then 132997 else 133313)
      else (if v < 8053685 then 133377 else 133441))
    else
      (if v < 8054365 then (if v < 8054310 then 133505 else 133569)
      else (if v < 8054935 then 133633 else 133697)))
  else
    (if v < 8056240 then
      (if v < 8055615 then (if v < 8055560 then 133761 else 133825)
      else (if v < 8056185 then 133889 else 133953))
    else
      (if v < 8058278 then (if v < 8057465 then 134017 else 134081)
      else (if v < 8072240 then 134145 else 134209))))

private def key2b104 (v : ℕ) : ℕ :=
  (if v < 8136453 then
    (if v < 8105058 then
      (if v < 8087798 then (if v < 8087715 then 134273 else 134337)
      else (if v < 8104265 then 134401 else 134465))
    else
      (if v < 8121193 then (if v < 8120390 then 134529 else 134593)
      else (if v < 8135840 then 134657 else 134721)))
  else
    (if v < 8168473 then
      (if v < 8152963 then (if v < 8151615 then 134785 else 134849)
      else (if v < 8166840 then 134913 else 134977))
    else
      (if v < 8182608 then (if v < 8181890 then 135041 else 135105)
      else (if v < 8198390 then 135169 else 135233))))

private def key2b105 (v : ℕ) : ℕ :=
  (if v < 8261390 then
    (if v < 8229740 then
      (if v < 8214628 then (if v < 8212965 then 135297 else 135361)
      else (if v < 8228638 then 135425 else 135489))
    else
      (if v < 8246023 then (if v < 8244715 then 135553 else 135617)
      else (if v < 8260158 then 135681 else 135745)))
  else
    (if v < 8292803 then
      (if v < 8275668 then (if v < 8275140 then 135809 else 135873)
      else (if v < 8291965 then 135937 else 136001))
    else
      (if v < 8307438 then (if v < 8306615 then 136065 else 136129)
      else (if v < 8323573 then 136193 else 136257))))

private def key2b106 (v : ℕ) : ℕ :=
  (if v < 8366020 then
    (if v < 8343387 then
      (if v < 8339640 then (if v < 8337708 then 136321 else 136385)
      else (if v < 8340762 then 136449 else 136517))
    else
      (if v < 8354468 then (if v < 8353765 then 136837 else 137153)
      else (if v < 8365680 then 137217 else 137281)))
  else
    (if v < 8367270 then
      (if v < 8366645 then (if v < 8366305 then 137345 else 137409)
      else (if v < 8366930 then 137473 else 137537))
    else
      (if v < 8367895 then (if v < 8367555 then 137601 else 137665)
      else (if v < 8368180 then 137729 else 137793))))

private def key2b107 (v : ℕ) : ℕ :=
  (if v < 8418383 then
    (if v < 8386238 then
      (if v < 8370978 then (if v < 8369715 then 137857 else 137921)
      else (if v < 8385365 then 137985 else 138049))
    else
      (if v < 8402965 then (if v < 8401123 then 138113 else 138177)
      else (if v < 8416640 then 138241 else 138305)))
  else
    (if v < 8434265 then
      (if v < 8420887 then (if v < 8419387 then 138369 else 138437)
      else (if v < 8433268 then 138757 else 139073))
    else
      (if v < 8444360 then (if v < 8444190 then 139137 else 139201)
      else (if v < 8444815 then 139265 else 139329))))

private def key2b108 (v : ℕ) : ℕ :=
  (if v < 8449340 then
    (if v < 8446235 then
      (if v < 8445610 then (if v < 8445440 then 139393 else 139457)
      else (if v < 8446065 then 139521 else 139585))
    else
      (if v < 8446860 then (if v < 8446690 then 139649 else 139713)
      else (if v < 8449153 then 139777 else 139841)))
  else
    (if v < 8480215 then
      (if v < 8465038 then (if v < 8462865 then 139905 else 139969)
      else (if v < 8478673 then 140033 else 140097))
    else
      (if v < 8495933 then (if v < 8495515 then 140161 else 140225)
      else (if v < 8510390 then 140289 else 140353))))

private def key2b109 (v : ℕ) : ℕ :=
  (if v < 8573483 then
    (if v < 8542240 then
      (if v < 8527715 then (if v < 8527328 then 140417 else 140481)
      else (if v < 8540713 then 140545 else 140609))
    else
      (if v < 8559348 then (if v < 8559340 then 140673 else 140737)
      else (if v < 8573140 then 140801 else 140865)))
  else
    (if v < 8605503 then
      (if v < 8588390 then (if v < 8587743 then 140929 else 140993)
      else (if v < 8604840 then 141057 else 141121))
    else
      (if v < 8620365 then (if v < 8619513 then 141185 else 141249)
      else (if v < 8636898 then 141313 else 141377))))

private def key2b110 (v : ℕ) : ℕ :=
  (if v < 8698313 then
    (if v < 8668265 then
      (if v < 8652640 then (if v < 8651033 then 141441 else 141505)
      else (if v < 8666543 then 141569 else 141633))
    else
      (if v < 8683840 then (if v < 8683678 then 141697 else 141761)
      else (if v < 8697240 then 141825 else 141889)))
  else
    (if v < 8730890 then
      (if v < 8714448 then (if v < 8713840 then 141953 else 142017)
      else (if v < 8728583 then 142081 else 142145))
    else
      (if v < 8732762 then (if v < 8732012 then 142209 else 142277)
      else (if v < 8743765 then 142597 else 142913))))

private def key2b111 (v : ℕ) : ℕ :=
  (if v < 8758670 then
    (if v < 8757420 then
      (if v < 8756795 then (if v < 8756655 then 142977 else 143041)
      else (if v < 8757280 then 143105 else 143169))
    else
      (if v < 8758045 then (if v < 8757905 then 143233 else 143297)
      else (if v < 8758530 then 143361 else 143425)))
  else
    (if v < 8761853 then
      (if v < 8759295 then (if v < 8759155 then 143489 else 143553)
      else (if v < 8761590 then 143617 else 143681))
    else
      (if v < 8777113 then (if v < 8775990 then 143745 else 143809)
      else (if v < 8791998 then 143873 else 143937))))

private def key2b112 (v : ℕ) : ℕ :=
  (if v < 8834890 then
    (if v < 8811512 then
      (if v < 8809258 then (if v < 8807890 then 144001 else 144065)
      else (if v < 8809387 then 144129 else 144197))
    else
      (if v < 8824265 then (if v < 8824143 then 144517 else 144833)
      else (if v < 8834785 then 144897 else 144961)))
  else
    (if v < 8836140 then
      (if v < 8835515 then (if v < 8835410 then 145025 else 145089)
      else (if v < 8836035 then 145153 else 145217))
    else
      (if v < 8836765 then (if v < 8836660 then 145281 else 145345)
      else (if v < 8837285 then 145409 else 145473))))

private def key2b113 (v : ℕ) : ℕ :=
  (if v < 8886808 then
    (if v < 8855913 then
      (if v < 8840028 then (if v < 8838090 then 145537 else 145601)
      else (if v < 8853490 then 145665 else 145729))
    else
      (if v < 8869590 then (if v < 8869548 then 145793 else 145857)
      else (if v < 8886765 then 145921 else 145985)))
  else
    (if v < 8918203 then
      (if v < 8902943 then (if v < 8900390 then 146049 else 146113)
      else (if v < 8916465 then 146177 else 146241))
    else
      (if v < 8932865 then (if v < 8931588 then 146305 else 146369)
      else (if v < 8947098 then 146433 else 146497))))

private def key2b114 (v : ℕ) : ℕ :=
  (if v < 9010990 then
    (if v < 8978618 then
      (if v < 8964390 then (if v < 8964358 then 146561 else 146625)
      else (if v < 8978390 then 146689 else 146753))
    else
      (if v < 8996715 then (if v < 8996378 then 146817 else 146881)
      else (if v < 9010388 then 146945 else 147009)))
  else
    (if v < 9041908 then
      (if v < 9027773 then (if v < 9026590 then 147073 else 147137)
      else (if v < 9040765 then 147201 else 147265))
    else
      (if v < 9058265 then (if v < 9057418 then 147329 else 147393)
      else (if v < 9072590 then 147457 else 147521))))

private def key2b115 (v : ℕ) : ℕ :=
  (if v < 9123262 then
    (if v < 9105323 then
      (if v < 9089188 then (if v < 9087865 then 147585 else 147649)
      else (if v < 9103215 then 147713 else 147777))
    else
      (if v < 9119458 then (if v < 9119015 then 147841 else 147905)
      else (if v < 9122137 then 147969 else 148037)))
  else
    (if v < 9147070 then
      (if v < 9136890 then (if v < 9136218 then 148357 else 148673)
      else (if v < 9146880 then 148737 else 148801))
    else
      (if v < 9147695 then (if v < 9147505 then 148865 else 148929)
      else (if v < 9148130 then 148993 else 149057))))

private def key2b116 (v : ℕ) : ℕ :=
  (if v < 9167988 then
    (if v < 9149570 then
      (if v < 9148945 then (if v < 9148755 then 149121 else 149185)
      else (if v < 9149380 then 149249 else 149313))
    else
      (if v < 9152728 then (if v < 9150340 then 149377 else 149441)
      else (if v < 9166615 then 149505 else 149569)))
  else
    (if v < 9199140 then
      (if v < 9182873 then (if v < 9181715 then 149633 else 149697)
      else (if v < 9197008 then 149761 else 149825))
    else
      (if v < 9202512 then (if v < 9202137 then 149889 else 149957)
      else (if v < 9214265 then 150277 else 150593))))

private def key2b117 (v : ℕ) : ℕ :=
  (if v < 9227460 then
    (if v < 9226210 then
      (if v < 9225585 then (if v < 9225215 then 150657 else 150721)
      else (if v < 9225840 then 150785 else 150849))
    else
      (if v < 9226835 then (if v < 9226465 then 150913 else 150977)
      else (if v < 9227090 then 151041 else 151105)))
  else
    (if v < 9230903 then
      (if v < 9228085 then (if v < 9227715 then 151169 else 151233)
      else (if v < 9229965 then 151297 else 151361))
    else
      (if v < 9246788 then (if v < 9244115 then 151425 else 151489)
      else (if v < 9260423 then 151553 else 151617))))

private def key2b118 (v : ℕ) : ℕ :=
  (if v < 9323490 then
    (if v < 9293515 then
      (if v < 9278015 then (if v < 9277683 then 151681 else 151745)
      else (if v < 9290693 then 151809 else 151873))
    else
      (if v < 9309078 then (if v < 9308340 then 151937 else 152001)
      else (if v < 9322463 then 152065 else 152129)))
  else
    (if v < 9355640 then
      (if v < 9338090 then (if v < 9337973 then 152193 else 152257)
      else (if v < 9355233 then 152321 else 152385))
    else
      (if v < 9371515 then (if v < 9369493 then 152449 else 152513)
      else (if v < 9385465 then 152577 else 152641))))

private def key2b119 (v : ℕ) : ℕ :=
  (if v < 9448293 then
    (if v < 9418648 then
      (if v < 9401615 then (if v < 9401263 then 152705 else 152769)
      else (if v < 9415965 then 152833 else 152897))
    else
      (if v < 9432783 then (if v < 9432015 then 152961 else 153025)
      else (if v < 9448265 then 153089 else 153153)))
  else
    (if v < 9480063 then
      (if v < 9465428 then (if v < 9464465 then 153217 else 153281)
      else (if v < 9478490 then 153345 else 153409))
    else
      (if v < 9496198 then (if v < 9495715 then 153473 else 153537)
      else (if v < 9510265 then 153601 else 153665))))

private def key2b120 (v : ℕ) : ℕ :=
  (if v < 9538720 then
    (if v < 9527093 then
      (if v < 9514637 then (if v < 9514512 then 153729 else 153797)
      else (if v < 9526890 then 154117 else 154433))
    else
      (if v < 9538095 then (if v < 9537605 then 154497 else 154561)
      else (if v < 9538230 then 154625 else 154689)))
  else
    (if v < 9539970 then
      (if v < 9539345 then (if v < 9538855 then 154753 else 154817)
      else (if v < 9539480 then 154881 else 154945))
    else
      (if v < 9540595 then (if v < 9540105 then 155009 else 155073)
      else (if v < 9542215 then 155137 else 155201))))

private def key2b121 (v : ℕ) : ℕ :=
  (if v < 9592762 then
    (if v < 9574215 then
      (if v < 9558863 then (if v < 9557240 then 155265 else 155329)
      else (if v < 9573748 then 155393 else 155457))
    else
      (if v < 9590390 then (if v < 9587883 then 155521 else 155585)
      else (if v < 9592512 then 155649 else 155717)))
  else
    (if v < 9616135 then
      (if v < 9605893 then (if v < 9604265 then 156037 else 156353)
      else (if v < 9615790 then 156417 else 156481))
    else
      (if v < 9616760 then (if v < 9616415 then 156545 else 156609)
      else (if v < 9617040 then 156673 else 156737))))

private def key2b122 (v : ℕ) : ℕ :=
  (if v < 9634740 then
    (if v < 9618635 then
      (if v < 9618010 then (if v < 9617665 then 156801 else 156865)
      else (if v < 9618290 then 156929 else 156993))
    else
      (if v < 9621840 then (if v < 9621778 then 157057 else 157121)
      else (if v < 9634538 then 157185 else 157249)))
  else
    (if v < 9668558 then
      (if v < 9651465 then (if v < 9651298 then 157313 else 157377)
      else (if v < 9666140 then 157441 else 157505))
    else
      (if v < 9683515 then (if v < 9681568 then 157569 else 157633)
      else (if v < 9697090 then 157697 else 157761))))

private def key2b123 (v : ℕ) : ℕ :=
  (if v < 9743765 then
    (if v < 9714115 then (if v < 9713338 then 157825 else 157889)
    else (if v < 9728848 then 157953 else (if v < 9730590 then 158017 else 158081)))
  else
    (if v < 9746887 then (if v < 9746108 then 158145 else 158209)
    else (if v < 9760368 then 158297 else (if v < 9761515 then 159873 else 159937))))

private def lookup2 (v : ℕ) : ℕ :=
  (if v < 4851905 then
    (if v < 2507930 then
      (if v < 1120365 then
        (if v < 496188 then
          (if v < 162995 then
            (if v < 8250 then key2b0 v else (if v < 58033 then key2b1 v else key2b2 v))
          else
            (if v < 244965 then (if v < 213133 then key2b3 v else key2b4 v)
            else (if v < 371358 then key2b5 v else key2b6 v)))
        else
          (if v < 808263 then
            (if v < 631485 then (if v < 555555 then key2b7 v else key2b8 v)
            else (if v < 683015 then key2b9 v else key2b10 v))
          else
            (if v < 963490 then (if v < 920262 then key2b11 v else key2b12 v)
            else (if v < 1024015 then key2b13 v else key2b14 v))))
      else
        (if v < 1804290 then
          (if v < 1432413 then
            (if v < 1335505 then (if v < 1246168 then key2b15 v else key2b16 v)
            else (if v < 1390012 then key2b17 v else key2b18 v))
          else
            (if v < 1683215 then (if v < 1559015 then key2b19 v else key2b20 v)
            else (if v < 1728105 then key2b21 v else key2b22 v)))
        else
          (if v < 2151090 then
            (if v < 1995965 then (if v < 1871015 then key2b23 v else key2b24 v)
            else (if v < 2104390 then key2b25 v else key2b26 v))
          else
            (if v < 2308473 then (if v < 2196685 then key2b27 v else key2b28 v)
            else (if v < 2432803 then key2b29 v else key2b30 v)))))
    else
      (if v < 3756635 then
        (if v < 3058203 then
          (if v < 2745503 then
            (if v < 2574890 then key2b31 v
            else (if v < 2621798 then key2b32 v else key2b33 v))
          else
            (if v < 2902215 then (if v < 2871708 then key2b34 v else key2b35 v)
            else (if v < 2976535 then key2b36 v else key2b37 v)))
        else
          (if v < 3370903 then
            (if v < 3287945 then (if v < 3181908 then key2b38 v else key2b39 v)
            else (if v < 3340133 then key2b40 v else key2b41 v))
          else
            (if v < 3620063 then (if v < 3496265 then key2b42 v else key2b43 v)
            else (if v < 3680480 then key2b44 v else key2b45 v))))
      else
        (if v < 4148185 then
          (if v < 3914650 then
            (if v < 3912650 then (if v < 3808558 then key2b46 v else key2b47 v)
            else (if v < 3913650 then key2b48 v else key2b49 v))
          else
            (if v < 4041208 then (if v < 3917965 then key2b50 v else key2b51 v)
            else (if v < 4074478 then key2b52 v else key2b53 v)))
        else
          (if v < 4509633 then
            (if v < 4354533 then (if v < 4229590 then key2b54 v else key2b55 v)
            else (if v < 4459520 then key2b56 v else key2b57 v))
          else
            (if v < 4666890 then (if v < 4543090 then key2b58 v else key2b59 v)
            else (if v < 4790990 then key2b60 v else key2b61 v))))))
  else
    (if v < 7195755 then
      (if v < 5868450 then
        (if v < 5416838 then
          (if v < 5104740 then
            (if v < 4928515 then key2b62 v
            else (if v < 4980515 then key2b63 v else key2b64 v))
          else
            (if v < 5260365 then (if v < 5215887 then key2b65 v else key2b66 v)
            else (if v < 5320710 then key2b67 v else key2b68 v)))
        else
          (if v < 5728490 then
            (if v < 5632220 then (if v < 5542015 then key2b69 v else key2b70 v)
            else (if v < 5686262 then key2b71 v else key2b72 v))
          else
            (if v < 5866450 then (if v < 5840637 then key2b73 v else key2b74 v)
            else (if v < 5867450 then key2b75 v else key2b76 v))))
      else
        (if v < 6492235 then
          (if v < 6136548 then
            (if v < 6023455 then (if v < 5947553 then key2b77 v else key2b78 v)
            else (if v < 6088018 then key2b79 v else key2b80 v))
          else
            (if v < 6386515 then (if v < 6260253 then key2b81 v else key2b82 v)
            else (if v < 6416603 then key2b83 v else key2b84 v)))
        else
          (if v < 6854883 then
            (if v < 6699783 then (if v < 6574590 then key2b85 v else key2b86 v)
            else (if v < 6803655 then key2b87 v else key2b88 v))
          else
            (if v < 7011265 then (if v < 6885653 then key2b89 v else key2b90 v)
            else (if v < 7134813 then key2b91 v else key2b92 v)))))
    else
      (if v < 8444985 then
        (if v < 7762088 then
          (if v < 7448490 then
            (if v < 7272340 then key2b93 v
            else (if v < 7324890 then key2b94 v else key2b95 v))
          else
            (if v < 7604488 then (if v < 7561512 then key2b96 v else key2b97 v)
            else (if v < 7664790 then key2b98 v else key2b99 v)))
        else
          (if v < 8074163 then
            (if v < 7975995 then (if v < 7885140 then key2b100 v else key2b101 v)
            else (if v < 8030262 then key2b102 v else key2b103 v))
          else
            (if v < 8324465 then (if v < 8199993 then key2b104 v else key2b105 v)
            else (if v < 8368520 then key2b106 v else key2b107 v))))
      else
        (if v < 9148320 then
          (if v < 8792340 then
            (if v < 8637215 then (if v < 8512068 then key2b108 v else key2b109 v)
            else (if v < 8745343 then key2b110 v else key2b111 v))
          else
            (if v < 8948715 then (if v < 8837390 then key2b112 v else key2b113 v)
            else (if v < 9074553 then key2b114 v else key2b115 v)))
        else
          (if v < 9510333 then
            (if v < 9262090 then (if v < 9215018 then key2b116 v else key2b117 v)
            else (if v < 9387253 then key2b118 v else key2b119 v))
          else
            (if v < 9617385 then (if v < 9543603 then key2b120 v else key2b121 v)
            else (if v < 9699953 then key2b122 v else key2b123 v)))))))

private def xxP0 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 851286838797865205792518144 else 297511427759868846735437)
      else (if x < 3 then 1006152226663783809715191831 else 2282452014316508590783856708))
    else
      (if x < 6 then
        (if x < 5 then 251466152433830080974999596 else 1334833554809896870133243904)
      else (if x < 7 then 37838903204894256209972 else 39247625885544291210805316)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 2185737942989765889700659288 else 1605699131085912507595046981)
      else (if x < 11 then 2302304776132883086925963264 else 14255886797815133921282))
    else
      (if x < 14 then
        (if x < 13 then 1006152186311532178848370751 else 1121883273610359924022312993)
      else (if x < 15 then 1509103095847332050611740791 else 6170371550445733538458292224))))

private def xxP1 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 817634720035564603453867 else 8745520521336886803726512511)
      else (if x < 3 then 1508739501433132821690450323 else 7217004284252872849060729401))
    else
      (if x < 6 then
        (if x < 5 then 8105691782460997612724342784 else 675502563975573392486977)
      else (if x < 7 then 6327669510449844694700269721 else 8182010048609508151871406653)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 4218749788922586769391931686 else 852349371390228676064722944)
      else (if x < 11 then 179452406441077954396362 else 1007923085271829185544491631))
    else
      (if x < 14 then
        (if x < 13 then 11470288646910216934722109733 else 11857154597223169963023716521)
      else (if x < 15 then 3754928318217051722740424704 else 1100803777807587992863022))))

private def xxP2 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 41608924419162224643432741 else 6537871009000168861204480563)
      else (if x < 3 then 1122719675609688094510580281 else 11973593273916018017213784064))
    else
      (if x < 6 then
        (if x < 5 then 2257956532498958053806082 else 10678149586676671614251430051)
      else (if x < 7 then 638313205242249898371318268 else 3443384695489262385396458091)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 8591056609698440058742657024 else 2470030573070890957066542)
      else (if x < 11 then 3908046758969836062225379936 else 1025169144623497455830303223))
    else
      (if x < 14 then
        (if x < 13 then 1895959502315199706840645701 else 853789693105558810072899584)
      else (if x < 15 then 557587481897228108083527 else 11162191592003886703281696896))))

private def xxP3 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 2862736701712478323479675178 else 3735770333305624863757320736)
      else (if x < 3 then 8106376525684060854479007744 else 1241984865102210011177412))
    else
      (if x < 6 then
        (if x < 5 then 3425184976328450395797598556 else 1315311589349852254033674508)
      else (if x < 7 then 4120029351752875110051377696 else 1336368324043493248543637504)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 392304725371719456747947 else 41609183826481857035420041)
      else (if x < 11 then 3636449157146814783999180963 else 10309965032402721938363072956))
    else
      (if x < 14 then
        (if x < 13 then 11974655806473154155235364864 else 2729904844837756739194882)
      else (if x < 15 then 8260888214434732639429337101 else 4990445838871852726416834918))))

private def xxP4 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 5379437182632637568731062891 else 11008790189758598390929485824)
      else (if x < 3 then 1171668126217878448599217 else 11162781951224887267092246736))
    else
      (if x < 6 then
        (if x < 5 then 541598787989783950414316123 else 8667125116151552219222802626)
      else (if x < 7 then 5688194320844618226222096384 else 439672399818882823680077)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 3907456197987534394407764071 else 9632721550961740231663943703)
      else (if x < 11 then 3249838678236850900540629161 else 3271145483831601275345772544))
    else
      (if x < 14 then
        (if x < 13 then 2304517323720392392437837 else 5842446146809131216283025481)
      else (if x < 15 then 3249592727759857459962839283 else 8472162302252950154182398246))))

private def xxP5 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 11007066525840347610634850304 else 2635284724729379179192872)
      else (if x < 3 then 41609443233844449588687341 else 735027305469425527396761988))
    else
      (if x < 6 then
        (if x < 5 then 7410904392677197942694285631 else 11975718338854411392974065664)
      else (if x < 7 then 250374281304887612743682 else 5843626842192793664607244776)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 9342579192901474073297551568 else 7312537469972356994569347691)
      else (if x < 11 then 1337265573672422015895834624 else 2824063979296154475171892))
    else
      (if x < 14 then
        (if x < 13 then 6325308188857836525591114161 else 58029151932010824277688398)
      else
        (if x < 15 then 27530500405185990048868320801 else 22614808624133692558910173184))))

private def xxP6 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 12128394980636130765519127 else 20834191557619492465668231871)
      else (if x < 3 then 16402708562466631861120534728 else 14862019656821593000548260711))
    else
      (if x < 6 then
        (if x < 5 then 46804753143299377269798457344 else 9270008589698972421060137)
      else (if x < 7 then 44527481905728773198276294906 else 29362393861694163617935524683)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 743892214513976265272779421 else 44868087036840604082480943104)
      else (if x < 11 then 13734863431409850754437797 else 24226029053037334653597955266))
    else
      (if x < 14 then
        (if x < 13 then 58279897155627243947845225513 else 28699217464703399543052378931)
      else (if x < 15 then 36164151701387320161882046464 else 9580362804776876941333732))))

private def xxP7 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 27610785540923137449861953076 else 49962486414970038052360030093)
      else (if x < 3 then 33427108511487980572704593116 else 3766805070115848141229543424))
    else
      (if x < 6 then
        (if x < 5 then 13332339019330975407985192 else 37758559773405600073610621586)
      else (if x < 7 then 60020750496605825324411781298 else 22215359301751922481997997101)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 15371760972109599140665769984 else 205283739515520720794427)
      else (if x < 11 then 13588310600758477760442299671 else 11083435215393723080014562628))
    else
      (if x < 14 then
        (if x < 13 then 14376090883880658746423407261 else 41957716184887899846249222144)
      else (if x < 15 then 7382502796689513227922437 else 10679920687398226775292922456))))

private def xxP8 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 55475189230317087438290288833 else 41363799754156614002851481221)
      else (if x < 3 then 18262156212691401847400955904 else 1221169099541019673682722))
    else
      (if x < 6 then
        (if x < 5 then 53415157679760408288821316 else 31199959632057375583843124663)
      else (if x < 7 then 25794253146298348132553511606 else 24075956037622328602229387264)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 10050869965191967400163157 else 49374992760601344036071539501)
      else (if x < 11 then 5957589146142442397850666118 else 23273899920005380641899038541))
    else
      (if x < 14 then
        (if x < 13 then 42443458801459458159181492224 else 6132459444892754177597867)
      else
        (if x < 15 then 20843633731099388769375410261 else 35358663027455474626639956073))))

private def xxP9 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 41075783832662350810157434026 else 20197311162341434251148406784)
      else (if x < 3 then 8941806340669240895592227 else 54687655071123661113161966221))
    else
      (if x < 6 then
        (if x < 5 then 42031934294855989522941871778 else 38080481536783876777574717561)
      else (if x < 7 then 49208791860129895536246226944 else 11397234707162692375900987)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 25192345894432547947931948756 else 57409469648502824197622334233)
      else (if x < 11 then 45712981945653070295696740521 else 3754338023075282028075208704))
    else
      (if x < 14 then
        (if x < 13 then 9367106850727914370847022 else 24226030292428086117322089241)
      else
        (if x < 15 then 40387794535022467695509505063 else 47064854462237792617084404906))))

private def xxP10 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 24071115612251842514830168064 else 1669822450038699656111957)
      else (if x < 3 then 59038134426774504693269927801 else 58666755285460875204110583393))
    else
      (if x < 6 then
        (if x < 5 then 37296260564867369200286444591 else 32771934185725082555370881024)
      else (if x < 7 then 4831213814625972657933042 else 52273936718899077367053797686)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 46964351587719786248504608973 else 23665479413426505204252231576)
      else (if x < 11 then 37120973986226742475177283584 else 8823170506728655885109402))
    else
      (if x < 14 then
        (if x < 13 then 23254404005390579790092834646 else 48801918423881068904846459053)
      else (if x < 15 then 25499389448041164432011785361 else 8111689188294120352845471744))))

private def xxP11 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 6556809062150868572202037 else 27603701945081906494382176931)
      else (if x < 3 then 35165235115372194038011660883 else 13791438791642173102899763571))
    else
      (if x < 6 then
        (if x < 5 then 1344632465353416665412501504 else 8657887926039108337133822)
      else (if x < 7 then 36312337268929903989491355916 else 25397114486670978139868366713)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 32079484223289930756414658831 else 36164387819655220186314788864)
      else (if x < 11 then 13948407897335711545980132 else 56629728932839827103722714851))
    else
      (if x < 14 then
        (if x < 13 then 26751111888971956461565378793 else 15062649655721660715719608141)
      else (if x < 15 then 35198522202764785511224909824 else 9435809647367776448984467))))

private def xxP12 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 11171636964841097496162583861 else 34391525196667730951426539998)
      else (if x < 3 then 30430744230535248087552786626 else 5696458462154455775210000384))
    else
      (if x < 6 then
        (if x < 5 then 14606772376270709215745952 else 40181135762142664113833301821)
      else (if x < 7 then 31393387601589566619443530703 else 37108616785142604424128213786)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 39544232734704485326395756544 else 7618621120836431461622462)
      else (if x < 11 then 17943510835623426689216403856 else 49188776611656226250466265658))
    else
      (if x < 14 then
        (if x < 13 then 6060215062595818998015744121 else 11018282146905666129652834304)
      else (if x < 15 then 13850905825223638410936872 else 36312336087185428773161424466))))

private def xxP13 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 46674210468613975006878106488 else 41269683220686657384950670256)
      else (if x < 3 then 60341015265453103330040049664 else 2614440530394827543367682))
    else
      (if x < 6 then
        (if x < 5 then 42120257885399673983589900651 else 31103244522777524089242255443)
      else (if x < 7 then 16989846985661480537305732316 else 49693708062939811549687578624)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 5185247924409828936358392 else 18414566240889017527184971911)
      else (if x < 11 then 58086471232150636130016955398 else 940037493636293875457505426))
    else
      (if x < 14 then
        (if x < 13 then 46801589157208347978728157184 else 11538819570244404343501877)
      else
        (if x < 15 then 45021559360648455401503367746 else 50252629205833239505645077353))))

private def xxP14 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 12447122378736783472362402836 else 22613840538778111785268281344)
      else (if x < 3 then 14582670883004632692165387 else 56628548756270846838405829531))
    else
      (if x < 6 then
        (if x < 5 then 39033799553743974899216548558 else 22504556967893960788135885296)
      else (if x < 7 then 32775287065973026459849007104 else 10192368169230508073862422)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 24226030350074147616351491766 else 43772787896360688310183527513)
      else (if x < 11 then 14189153267937110027006042306 else 36154706968034638656853950464))
    else
      (if x < 14 then
        (if x < 13 then 11940105246080172601877732 else 15524478679713442575751488326)
      else
        (if x < 15 then 11276862205266510102040413343 else 43107367343445545290760017116))))

private def xxP15 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 15855472970416425001370087424 else 6840525905456610644851692)
      else (if x < 3 then 13585948356829314007397758711 else 57602898713437257797331845798))
    else
      (if x < 6 then
        (if x < 5 then 56056426372795015506219181726 else 39543784109925286919190953984)
      else (if x < 7 then 14373103588091435591580302 else 37760921008528473054984635546)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 44933355858760330776967908378 else 11961190002916147269424752511)
      else (if x < 11 then 17781560976505211305232646144 else 12695165089780425147024562))
    else
      (if x < 14 then
        (if x < 13 then 22780987537940300467838457081 else 4700303942515049286483312708)
      else (if x < 15 then 2678173525925530488184983971 else 6184113637082791866061819904))))

private def xxP16 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 12436069096329318285907347 else 53416454716573371055157816)
      else (if x < 3 then 16692850372790605250245429788 else 11284192552411760512916774981))
    else
      (if x < 6 then
        (if x < 5 then 24066511304269647097201291264 else 12410612406710011412707157)
      else (if x < 7 then 37273928504132681520668274751 else 27718252314290456538078249368)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 32954162354842647256351262541 else 54532126701760249767686836224)
      else (if x < 11 then 14394438710284134310464367 else 57102555899995593797178544261))
    else
      (if x < 14 then
        (if x < 13 then 32940811244286907099560020573 else 14470559922973985151485818651)
      else (if x < 15 then 44384091696295698973187190784 else 8352230930277514473574977))))

private def xxP17 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 18428735496300867210072302096 else 15435567560370840380983214403)
      else (if x < 3 then 35650823261440007013932859686 else 25032636651747206995229650944))
    else
      (if x < 6 then
        (if x < 5 then 1952501741285963002206237 else 37278651746835952050359083381)
      else (if x < 7 then 6634587962701093388356158108 else 7027355718301596083251046396)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 52122586427318306679030472704 else 5824611588548571690271647)
      else (if x < 11 then 24226031589464684331723625741 else 25880685275755912057847810188))
    else
      (if x < 14 then
        (if x < 13 then 32554793868351204997434868281 else 24076428274158128651082072064)
      else (if x < 15 then 4029564891341995316655957 else 46951827565564809819159463051))))

private def xxP18 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 19981127471997821306808566643 else 46976523000584245169388268591)
      else (if x < 3 then 44860602086025874163876225024 else 13096796839328551408396417))
    else
      (if x < 6 then
        (if x < 5 then 28086564304183907014786531686 else 44546499803671824167568673473)
      else (if x < 7 then 57506550087349300124870216201 else 861463538569939159686467584)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 8233595096336929463092152 else 47441775411299244622324770521)
      else (if x < 11 then 22205551689395919762887804803 else 23084488567076653007429130611))
    else
      (if x < 14 then
        (if x < 13 then 44381824959763281244916895744 else 11869471355456528856107287)
      else
        (if x < 15 then 39704765192744278238102111556 else 44836640807422220067657484758))))

private def xxP19 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 35552103544142548323554866321 else 49698123475217083029737365504)
      else (if x < 3 then 5115391784250463435758447 else 36312334963086800255067292416))
    else
      (if x < 6 then
        (if x < 5 then 10890005228284031856856271838 else 17569423629403343136777922206)
      else (if x < 7 then 36154943086302538681273892864 else 1550755079671365913724132)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 44528664676371164535890650101 else 48511778659999672498189765168)
      else (if x < 11 then 24728154696179569043528632141 else 47287190103065577119743053824))
    else
      (if x < 14 then
        (if x < 13 then 2943997412887965554647842 else 47430559133737302523965720986)
      else (if x < 15 then 31973673412619554174554604498 else 3840277716105850017757971251))))

private def xxP20 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 29868481600849752855955984384 else 14017196965878982793728702)
      else (if x < 3 then 3907458792060902621892437696 else 4797020867104417477484873328))
    else
      (if x < 6 then
        (if x < 5 then 34693715905057702301779159036 else 15368077525442187483171180544)
      else (if x < 7 then 12931283413927343380727712 else 30029816688026830844085138481)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 58860182303706252280112089533 else 27820879815975803468450046871)
      else (if x < 11 then 59371773156769547189900898304 else 10312012563136889906361497))
    else
      (if x < 14 then
        (if x < 13 then 36312337384222026935121360966 else 32167101210227028671437211613)
      else
        (if x < 15 then 26759622626800069765313933631 else 60331570532100421877440753664))))

private def xxP21 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 4974182092088820983111682 else 30033951024189979109479439026)
      else (if x < 3 then 52863911293805240125866641818 else 26655352025239779562893956316))
    else
      (if x < 6 then
        (if x < 5 then 1336084982509144422884122624 else 13450830069503105466021767)
      else (if x < 7 then 54688245805044190196280905911 else 55668619448982068655365816773)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 34781104564679386899678690051 else 10527321315172186324178141184)
      else (if x < 11 then 10949244159852677921487752 else 8747882390566693857133703621))
    else
      (if x < 14 then
        (if x < 13 then 23656262471348090363686423103 else 10032221497772272047779748086)
      else (if x < 15 then 58883976310247272624910905344 else 5137937917127903318467512))))

private def xxP22 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 8268563627942792257952967281 else 48705205245794000928862372433)
      else (if x < 3 then 44265221721273945258582988046 else 20682487095105234036436271104))
    else
      (if x < 6 then
        (if x < 5 then 6649872907051165393287047 else 24226031647110745778324228266)
      else (if x < 7 then 29265678637093917976585832638 else 60125383654781981142678108806)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 36160019630820534147755454464 else 14299847687598216614421732)
      else (if x < 11 then 3438171818503747649212223576 else 33037525373414524242267996593))
    else
      (if x < 14 then
        (if x < 13 then 52772872383903453618569041116 else 27944140870717216609888231424)
      else (if x < 15 then 345109911880349497715067 else 49859624318104570031732095836))))

private def xxP23 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 55185046930268690270251910298 else 29465963461245319332808366351)
      else (if x < 3 then 3269516267889125264640937984 else 13779926177607114993563052))
    else
      (if x < 6 then
        (if x < 5 then 1502001433705679204336571421 else 18336989124275181635009251003)
      else (if x < 7 then 9546289121951635844842094636 else 54051696747974372197304070144)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 3250432124118444125329812 else 34867293390343704570278394831)
      else (if x < 11 then 14371713237444777212525939708 else 24438838279305514958632089846))
    else
      (if x < 14 then
        (if x < 13 then 54537604646946458177945083904 else 8893573834149975605331972)
      else (if x < 15 then 53417751753171585443894316 else 2185741113524049612583731788))))

private def xxP24 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 57220419336376929732192041481 else 24071823967055327839750795264)
      else (if x < 3 then 16562468747562177251157 else 25187621642922986646557813126))
    else
      (if x < 6 then
        (if x < 5 then 49478919085318172574702635743 else 42619667395300555584160286541)
      else (if x < 7 then 6174503621329367892531380224 else 7902625596195021182527742)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 32929940880539391086204081386 else 30522959461118339572480081948)
      else (if x < 11 then 48326387992155747713383803276 else 8109823853379928016416374784))
    else
      (if x < 14 then
        (if x < 13 then 7759052640183891654760852 else 42601349506950564453440237971)
      else
        (if x < 15 then 49285488203737448077936560153 else 33235922380475495589350204936))))

private def xxP25 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 856481442485123900357074944 else 7265164034591623273308362)
      else (if x < 3 then 49364957599239356205227821131 else 16305993654751119418001981983))
    else
      (if x < 6 then
        (if x < 5 then 28788020471681580553698149146 else 40029786456450729056411336704)
      else (if x < 7 then 2282116326369229009696272 else 24226029283621795345651562241)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 11373576017368751026470912188 else 18059487066843883122694134781)
      else (if x < 11 then 24066983540805232397689176064 else 6392910212561935725999957))
    else
      (if x < 14 then
        (if x < 13 then 34865520704355114945048998301 else 41741794243025752091797749893)
      else
        (if x < 15 then 56642024437282842246150892591 else 56949269986326665772381569024))))

private def xxP26 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 6604983725454186645259792 else 3913952887607620948573668811)
      else (if x < 3 then 42128648020503256640488734848 else 30916083572919902055062597701))
    else
      (if x < 6 then
        (if x < 5 then 25033486677265236240445251584 else 7644019685945203041078027)
      else (if x < 7 then 11168094838337995982351906396 else 56055475935642229303809147428)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 20669587686991750832651272736 else 20205669750500983401679519744)
      else (if x < 11 then 2424738389579799469609412 else 51791074648027384236938849306))
    else
      (if x < 14 then
        (if x < 13 then 54508050102351733245335308633 else 57312768297522532793989172196)
      else (if x < 15 then 37605323504349505354676629504 else 1572896522071120755179947))))

private def xxP27 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 36312336260123613217820828916 else 56829186949748720206138573838)
      else (if x < 3 then 3059363035516755517141185581 else 36160255749088219423823396864))
    else
      (if x < 6 then
        (if x < 5 then 3910496641580107705468132 else 32442357815161469661792985351)
      else (if x < 7 then 9826150847416442651473348418 else 34393659735757868069116856141)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 59375858003366153979883597824 else 11209579557981242084311217)
      else (if x < 11 then 23257944114281099812991254986 else 29555821629450986647474668998))
    else
      (if x < 14 then
        (if x < 13 then 37681344787148943041966355876 else 54055262134804017578007568384)
      else (if x < 15 then 13427621555702004736514577 else 28094830197969782202489173571))))

private def xxP28 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 38646941510471025122009415953 else 32264061231713925079871701161)
      else (if x < 3 then 51638213297791172425828204544 else 3486550448265362359029837))
    else
      (if x < 6 then
        (if x < 5 then 42116126143309936842909076231 else 8085297015024819574449113408)
      else (if x < 7 then 49581544568476178689105152746 else 47278973185022145516696162304)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 6769517301172295590586122 else 36312335078378923253126097466)
      else (if x < 11 then 17659991950960258337839513613 else 12249562032913482145677200131))
    else
      (if x < 14 then
        (if x < 13 then 60336883194886317315926257664 else 7333924533392116643655682)
      else
        (if x < 15 then 17932886767721316594088974276 else 14178283480342400976929425068))))

private def xxP29 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 36335614460956655479566980316 else 13424752882809936031389466624)
      else (if x < 3 then 6959016955628740702885142 else 30515630785587987485306443036))
    else
      (if x < 6 then
        (if x < 5 then 53250767664933891826065081273 else 8190638050249988829871071551)
      else (if x < 7 then 34714101849126451046216925184 else 10359668749460951499470502)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 32935253796475358689365639496 else 57506186717594399957036565728)
      else (if x < 11 then 7602563221548792981917090211 else 34707821101864798832259129344))
    else
      (if x < 14 then
        (if x < 13 then 10450600210433563589572762 else 20354869480345981612028101906)
      else (if x < 15 then 58376610938723636260728996308 else 5579595493042861743916490796))))

private def xxP30 (x : ℕ) : ℕ :=
  (if x < 2 then (if x < 1 then 8589687123358047111583535104 else 3107377644871822712711672)
  else
    (if x < 3 then 24226029341267856844680964766
    else (if x < 4 then 14758569378706971641144934638 else 52317718549)))

private def xx (n : ℕ) : ℕ :=
  let j := n / 8 % 16;
  let s := n / 128;
  let v :=
    (if s < 15 then
      (if s < 7 then
        (if s < 3 then (if s < 1 then xxP0 j else (if s < 2 then xxP1 j else xxP2 j))
        else
          (if s < 5 then (if s < 4 then xxP3 j else xxP4 j)
          else (if s < 6 then xxP5 j else xxP6 j)))
      else
        (if s < 11 then
          (if s < 9 then (if s < 8 then xxP7 j else xxP8 j)
          else (if s < 10 then xxP9 j else xxP10 j))
        else
          (if s < 13 then (if s < 12 then xxP11 j else xxP12 j)
          else (if s < 14 then xxP13 j else xxP14 j))))
    else
      (if s < 23 then
        (if s < 19 then
          (if s < 17 then (if s < 16 then xxP15 j else xxP16 j)
          else (if s < 18 then xxP17 j else xxP18 j))
        else
          (if s < 21 then (if s < 20 then xxP19 j else xxP20 j)
          else (if s < 22 then xxP21 j else xxP22 j)))
      else
        (if s < 27 then
          (if s < 25 then (if s < 24 then xxP23 j else xxP24 j)
          else (if s < 26 then xxP25 j else xxP26 j))
        else
          (if s < 29 then (if s < 28 then xxP27 j else xxP28 j)
          else (if s < 30 then xxP29 j else xxP30 j)))));
  (v >>> (12 * (n % 8))) % 4096

private def yyP0 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 232505713816461414982758400 else 425128278987321827717130)
      else (if x < 3 then 2031052100690609856640499755 else 2089023948885682568317370383))
    else
      (if x < 6 then
        (if x < 5 then 1741089312414963598486753292 else 232458490144593782528819200)
      else (if x < 7 then 543181676454288702894135 else 56741031850257353326600)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 1895595788951044409071239258 else 2224636028439659919211253772)
      else (if x < 11 then 232529325620731014316953600 else 425087926741876133437515))
    else
      (if x < 14 then
        (if x < 13 then 2321194360808798457818038395 else 2185737899173961441180909683)
      else (if x < 15 then 1740924029582433662628106252 else 232127924469681596915609600))))

private def yyP1 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 71279445791645799731645 else 8995055544062215083104715140)
      else (if x < 3 then 2959450856191125010480365658 else 5128018065914349992334110732))
    else
      (if x < 6 then
        (if x < 5 then 2650876813422183100609331200 else 661483022429295708303525)
      else (if x < 7 then 10349642717488698935350444335 else 11470288424522463416227463683)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 9962162963501073702229811337 else 5069743761452294954563686400)
      else (if x < 11 then 425099455954860617810530 else 11220069151966835688562266480))
    else
      (if x < 14 then
        (if x < 13 then 8375438499175462307908026633 else 11413558401952490784209223942)
      else (if x < 15 then 5070286833661171953903923200 else 1723888589327314651771285))))

private def yyP2 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 9187893488917709059880149450 else 3346306772516755513874055633)
      else (if x < 3 then 7060811543602758584191836422 else 234064094798039269332889600))
    else
      (if x < 6 then
        (if x < 5 then 1015931410013386022666290 else 1837624407662444374677021120)
      else (if x < 7 then 6054301098464876160842989933 else 6577689984635894732833136652)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 234843285338101777214873600 else 661546433126480175616045)
      else (if x < 11 then 10929336941914708844216369365 else 1992310056342012353805550033))
    else
      (if x < 14 then
        (if x < 13 then 7545751646037831595959173132 else 2651230990978748170321203200)
      else (if x < 15 then 71014273824283188060425 else 9866072620227148190612242685))))

private def yyP3 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 831741500066697208993415183 else 7546554448266735937086873737)
      else (if x < 3 then 5070688234748884345488486400 else 1606094599229808082719305))
    else
      (if x < 6 then
        (if x < 5 then 8318647559591197488301248955 else 154742925859315788827066508)
      else (if x < 7 then 4158704833432668464711086342 else 5068870123645949188110131200)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 1724147996662415220551935 else 3868619680852085974489915425)
      else (if x < 11 then 9632721466886538948843143258 else 7061874076047330503431618822))
    else
      (if x < 14 then
        (if x < 13 then 233237680698719735520665600 else 2786213557304738344919440)
      else (if x < 15 then 6189757300629025591311491220 else 2669308227076125286694125933))))

private def yyP4 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 1742458942846775625978839052 else 234607166978763614945177600)
      else (if x < 3 then 1251813420418364878541070 else 774360143620953797453463590))
    else
      (if x < 6 then
        (if x < 5 then 1025169256492899686644973783 else 9963485225985391339137515532)
      else (if x < 7 then 2651585168359434329264435200 else 2432024577055748596777325)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 9382501802389657056108921035 else 2282452051357204240471687308)
      else (if x < 11 then 5127994454156526514612736137 else 5068681228993637258481766400))
    else
      (if x < 14 then
        (if x < 13 then 2786369166521426595308080 else 5417225246639661858433831430)
      else (if x < 15 then 4023305548513539156363706383 else 8996060940110931410047508742))))

private def yyP5 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 5070404892682477000901939200 else 1723686828057136507412585)
      else (if x < 3 then 10638604068932754636161442025 else 3829877244534090246985351508))
    else
      (if x < 6 then
        (if x < 5 then 7062936608491902422673961222 else 232411266599400201711001600)
      else (if x < 7 then 1605737228742941685411965 else 10541890193595649747133161945)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 11373574272409606549372141933 else 8996486097203948255697981452)
      else (if x < 11 then 234371048619425452672921600 else 1842080407753199254426095))
    else
      (if x < 14 then
        (if x < 13 then 2708640820897550128958718440 else 58028456643787029970158158)
      else
        (if x < 15 then 12384171726840312831886417932 else 38931519851265822094320947200))))

private def yyP6 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 1845159235918213805816725 else 45166707734718905271281120635)
      else (if x < 3 then 40000938632590311024039559433 else 38977211210213013481655399787))
    else
      (if x < 6 then
        (if x < 5 then 41337400291081031521319526400 else 1015885258002845804217480)
      else (if x < 7 then 26703175204287928116353933905 else 32070384564340127150393788133)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 13842271484296418671536251767 else 41339714250333844865001267200)
      else (if x < 11 then 1725387739245565549796360 else 41587106290457887561011210500))
    else
      (if x < 14 then
        (if x < 13 then 58473326164641093258909321633 else 31242515533404979727946385497)
      else (if x < 15 then 234536331903803837373337600 else 6329660683500440790386990))))

private def yyP7 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 14902879685445561556379473295 else 44256358151891239527480558558)
      else (if x < 3 then 40440837001388681122063523852 else 12335199042789646841100185600))
    else
      (if x < 6 then
        (if x < 5 then 11288226230114958302311745 else 40913651168544645985809252665)
      else (if x < 7 then 59537179358278124228803822533 else 26891162782358223921883322832)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 2652293523296685557919539200 else 7156928015131677215172375)
      else (if x < 11 then 20516427881947842575057480235 else 17273134232036427836233352808))
    else
      (if x < 14 then
        (if x < 13 then 12386037781913807632065743437 else 29257941005386623840124006400)
      else (if x < 15 then 8099117928838571155846880 else 23801755053064299565618676380))))

private def yyP8 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 35938947907042482376690107383 else 54938547742434098186165473542)
      else (if x < 3 then 41338297541022395461306675200 else 7627884498219583563695760))
    else
      (if x < 6 then
        (if x < 5 then 48357092840266377381489775225 else 16402707353849640466847369258)
      else (if x < 7 then 7070967513964316737185527897 else 233709917980406153519513600)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 8099221727128782173758890 else 19252058937632399236926902770)
      else (if x < 11 then 4603592853439762648759533933 else 59772317877364617746678026252))
    else
      (if x < 14 then
        (if x < 13 then 242753249759860135823769600 else 5976255514010104015155520)
      else
        (if x < 15 then 30764577328354349146544589390 else 10213008656147606069542128158))))

private def yyP9 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 17216685966707679881384224607 else 26837067051777315608625971200)
      else (if x < 3 then 6565018114645906131087400 else 44208420536199346547203757335))
    else
      (if x < 6 then
        (if x < 5 then 6634586587180643141621384933 else 22059687463177605334872883962)
      else (if x < 7 then 17166675803133370176129126400 else 9282274800106455153235655)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 8811073823390531788430939480 else 51896768005442935991323068508)
      else (if x < 11 then 11421822543930831371425098442 else 41339832309531243613078323200))
    else
      (if x < 14 then
        (if x < 13 then 7626702577923863813757660 else 43037818311624942776322263700)
      else
        (if x < 15 then 46867636278608350297003655633 else 19149481605947987761131870297))))

private def yyP10 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 235834982756915327365529600 else 3968707850369087681293290)
      else (if x < 3 then 11511984317128716337050652870 else 37486375291417628145319151183))
    else
      (if x < 6 then
        (if x < 5 then 54937084673671755631055728652 else 48599549916161653771907993600)
      else (if x < 7 then 9518001377173656527361795 else 8511485014455160240341043615)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 33424382087566943189957872533 else 43821793258758808930984326382)
      else (if x < 11 then 51010034663698884875739443200 else 73032414377545327964925))
    else
      (if x < 14 then
        (if x < 13 then 55811159317760115190561555060 else 8085299300023049429522055808)
      else (if x < 15 then 7551869272393338552547227612 else 5078362080459632619626086400))))

private def yyP11 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 4558150111758459895583805 else 42177426098877785468950723205)
      else (if x < 3 then 19497557480810121958017468383 else 4169920454110958859302320217))
    else
      (if x < 6 then
        (if x < 5 then 41344318557619607872341811200 else 1725445737240108200775810)
      else (if x < 7 then 25629286307412856145175869675 else 28975534581213186980648583883)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 7061285222022171295887812697 else 240911526233546159704985600)
      else (if x < 11 then 8691910553307296730583940 else 52128939598906567694408323595))
    else
      (if x < 14 then
        (if x < 13 then 22012123502602914795322607183 else 25920387201690140281347031052)
      else (if x < 15 then 36513007080531895530396057600 else 7156068560852722923727445))))

private def yyP12 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 34630187203855662381950618465 else 8278724895073403360214255658)
      else (if x < 3 then 46230671680623204010190828157 else 14739662773588687516866355200))
    else
      (if x < 6 then
        (if x < 5 then 2434763293377591324201825 else 55324637020870744607492473410)
      else (if x < 7 then 21625265165683852261791368558 else 29308874192051684677267968137)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 53439290817217260656118886400 else 8691344882810264576494455)
      else (if x < 11 then 3008229918063357937341224430 else 59633894692606865048357307008))
    else
      (if x < 14 then
        (if x < 13 then 33182841473854089899563541992 else 41336998890028520702661939200)
      else (if x < 15 then 4677904596215457166359585 else 56577787808362220468453796275))))

private def yyP13 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 23172693240636820092950154008 else 31252669342038716722112555097)
      else (if x < 3 then 234182154030510709865881600 else 7511433696936969065637090))
    else
      (if x < 6 then
        (if x < 5 then 20225103819641490732564714945 else 18627132072366001730059501933)
      else (if x < 7 then 33183266631650794228931133452 else 24414658328343076505278361600)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 13647853203409498340252470 else 48659628314806240097914110815)
      else (if x < 11 then 55668619041889122498084080658 else 24472839626578111547790929932))
    else
      (if x < 14 then
        (if x < 13 then 38918533342910285247731507200 else 13650210752075540862198100)
      else
        (if x < 15 then 42748857248411151547590112385 else 47254494991042938723178120058))))

private def yyP14 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 26899168634920933958161511787 else 41342122657563978475943526400)
      else (if x < 3 then 6920860974377583128761355 else 12196067242409951863413646280))
    else
      (if x < 6 then
        (if x < 5 then 51413197677611243988076987508 else 38014294622428765809354363767)
      else (if x < 7 then 41347388096396307979545907200 else 1726684775921068380899610)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 14990737250129772134060040375 else 29459105052878849802049159758)
      else (if x < 11 then 31247828195627839324145297497 else 245161656666173809605017600))
    else
      (if x < 14 then
        (if x < 13 then 427279040691457492849615 else 36663544150278467587123026920)
      else
        (if x < 15 then 27331397397827187105561838558 else 16249924397184117946499235852))))

private def yyP15 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 12334018450992956029738905600 else 14239561166789130181736870)
      else (if x < 3 then 50585058157807114738938726915 else 54701478962791872091618544408))
    else
      (if x < 6 then
        (if x < 5 then 38979830682975631939995834832 else 2654064411079725654856499200)
      else (if x < 7 then 4204584272106614613956875 else 18098573792760386954969671985)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 24526690591368664890021513433 else 293237811362760467279055437)
      else (if x < 11 then 29247905976610603153455206400 else 14004093645213308480390755))
    else
      (if x < 14 then
        (if x < 13 then 9294643488306406615487988755 else 55281761021193208516594106758)
      else
        (if x < 15 then 18679037295093954177538785542 else 41345971386205249273617715200))))

private def yyP16 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 7629181534895086394799010 else 21760723799938261954538608225)
      else (if x < 3 then 47834777222818855745296007383 else 7061522780928208692091639897))
    else
      (if x < 6 then
        (if x < 5 then 244335241863166823543193600 else 2196840084319798876221515)
      else (if x < 7 then 41012727005345221912432056395 else 48124919477227467013324013933)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 35596162667539412910185738252 else 241572657963384072827289600)
      else (if x < 11 then 8927590450469527529780645 else 40435984317617032700467660515))
    else
      (if x < 14 then
        (if x < 13 then 5377304657781652088388846908 else 29305353867325087899509536607)
      else (if x < 15 then 26838837938680531654964531200 else 3612674371620843529871900))))

private def yyP17 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 41790570049891592823512749085 else 13888142946512880142980745558)
      else (if x < 3 then 9966887491746948867865395962 else 17171398169616102382388326400))
    else
      (if x < 6 then
        (if x < 5 then 426252377596906423379530 else 54750253239364097626037851855)
      else (if x < 7 then 10793290138862203395918267883 else 35593845682063178509243210442)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 41347506155593706727622963200 else 7627999614599366644860910)
      else (if x < 11 then 16441449271296612601006293575 else 17853418769725808736540296883))
    else
      (if x < 14 then
        (if x < 13 then 19154794268170847357330782297 else 246460307519285299610009600)
      else (if x < 15 then 12823721466527745689355915 else 33272648781961837116159006495))))

private def yyP18 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 20561410934473873827003631183 else 30760929464726160096771440652)
      else (if x < 3 then 48598369324364962960559513600 else 12469336313633080041986920))
    else
      (if x < 6 then
        (if x < 5 then 18182892003717843794264114740 else 28588678088321379906583791283)
      else (if x < 7 then 55910461158496607646888838382 else 51011805550602100922078003200)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 11878083930320124019549425 else 53393305228572659518044946810)
      else (if x < 11 then 15338852056475584534484616433 else 55905360282573750175498139612))
    else
      (if x < 14 then
        (if x < 13 then 5068327051683397184592486400 else 10463125828133197220127680)
      else
        (if x < 15 then 27670314534119892571248835580 else 38840370594960848097921467758))))

private def yyP19 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 28341943592243305997120432217 else 41337235008423103345593651200)
      else (if x < 3 then 1726742773915611031882185 else 59479208247816199453533499550))
    else
      (if x < 6 then
        (if x < 5 then 60407608053062104155494025133 else 7066597884245030892086724697)
      else (if x < 7 then 236779455736948490643865600 else 2789528910498313433049690)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 13443313083008014989843077220 else 5087162748538862320975087183)
      else (if x < 11 then 1744231992744544694646743052 else 36511826488735204719034777600))
    else
      (if x < 14 then
        (if x < 13 then 10107403497312146438349445 else 44301594193118345883444889590)
      else (if x < 15 then 3443020895827840024411374408 else 58319339581240612028316140157))))

private def yyP20 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 14741433660492118311569715200 else 14239814809534918380586325)
      else (if x < 3 then 52906782931683288987404665160 else 28878821524136479960929929183))
    else
      (if x < 6 then
        (if x < 5 then 17216074220621028262689280137 else 53429255788441025221098086400)
      else (if x < 7 then 14592717719268357139438330 else 48947409334036923774948136805)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 18530416825146523150731706383 else 57354864612866046339602453992)
      else (if x < 11 then 41344672735211374514985779200 else 4675598753189063600662835))
    else
      (if x < 14 then
        (if x < 13 then 29981418768033890293137826150 else 54604763109606035371398792133)
      else (if x < 15 then 31243224609002608677031467097 else 244807478792880682110361600))))

private def yyP21 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 1609052054127985768102840 else 41985768284474396763308268570)
      else (if x < 3 then 1702167716301856661535981933 else 9007111421825589340010045452))
    else
      (if x < 6 then
        (if x < 5 then 24413477737426209744515481600 else 1841792881116028926874470)
      else (if x < 7 then 58331035304068923599408385065 else 50832915042643559214709999408)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 36561507527195519565903441932 else 38920304230693110596303667200)
      else (if x < 11 then 10697867009050478248182600 else 40331003159223695875073504135))
    else
      (if x < 14 then
        (if x < 13 then 54508047747495473828140680683 else 14806368663490277543582823787)
      else (if x < 15 then 41346845024046710682202726400 else 12822233810835675691705230))))

private def yyP22 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 58135246658383517701020558655 else 10309719811030511392672186883)
      else (if x < 3 then 1754784175968231155377275767 else 41340304546320194150576947200))
    else
      (if x < 6 then
        (if x < 5 then 1724378932894674815202860 else 48840662793412817338814473375)
      else (if x < 7 then 444887543996308241585801008 else 31253140857850698920344209497)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 241029585289966838335897600 else 9282292656850115500915365)
      else (if x < 11 then 58424208615111373617866577420 else 10406436643763134631214318558))
    else
      (if x < 14 then
        (if x < 13 then 52520060168969981147523747852 else 12332837860075874520611225600)
      else (if x < 15 then 2433500844495660768358870 else 60256461544190096396464998040))))

private def yyP23 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 49865774963546308808244463158 else 51068498582713430655900346832)
      else (if x < 3 then 2655835298862551003415859200 else 1252240529296300364741375))
    else
      (if x < 6 then
        (if x < 5 then 15680723306452633178849863735 else 31780243346941590692763274058)
      else (if x < 7 then 48661486215922530429289167437 else 29252628343093550108079206400)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 5148071222703759750534630 else 55233826507159889097856501130)
      else (if x < 11 then 14178283154612475921189309258 else 42851060433226301315356897542))
    else
      (if x < 14 then
        (if x < 13 then 41338887836129135444648755200 else 7626875691868692829102260)
      else
        (if x < 15 then 55610645740341605262896241225 else 18820559713936314184832648633))))

private def yyP24 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 7066835443151068288290551897 else 240203171366569154482073600)
      else (if x < 3 then 11051853700263708519487265 else 2327100489446669260295606895))
    else
      (if x < 6 then
        (if x < 5 then 31199958723163414591405293933 else 11420007458593817323472650252)
      else (if x < 7 then 240392066166693261478809600 else 11878925387143699409205770)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 50107387703999799557200331640 else 541600658536088752585965658)
      else (if x < 11 then 41394021767062886615414048607 else 26840608826463571751901491200))
    else
      (if x < 14 then
        (if x < 13 then 663933508512425677456400 else 39372719563583839099821740835)
      else
        (if x < 15 then 21141695702085805945722506183 else 58320378501927360490803507962))))

private def yyP25 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 17161363140840081695719526400 else 6331228093756895383123405)
      else (if x < 3 then 40243145277486121373097564230 else 30136103253012929535822267258))
    else
      (if x < 6 then
        (if x < 5 then 59780626215454493288354122442 else 41340422605517378150289203200)
      else (if x < 7 then 7629296651274869475964160 else 50291371211699955909363926575)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 49285488638695024014988938133 else 19160106930393706953529694297)
      else (if x < 11 then 242328236143078328328089600 else 6921339823718762391818540))
    else
      (if x < 14 then
        (if x < 13 then 55033313246794743146902556995 else 3636450180409821405084911183)
      else (if x < 15 then 6584774255780564510071152652 else 48597188732568486897563033600))))

private def yyP26 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 663275991339610628608920 else 27854298992980312547393585865)
      else (if x < 3 then 23752977691955518467177710033 else 7552838078382556929705350382))
    else
      (if x < 6 then
        (if x < 5 then 51013576438384926270637363200 else 8925740187509809770333925)
      else (if x < 7 then 50975454742264905794353938560 else 22592408414928212286051977058)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 43812560311143093708490651612 else 5073049418166344139216486400)
      else (if x < 11 then 1607103405623648490271555 else 13163206572241916318308544830))
    else
      (if x < 14 then
        (if x < 13 then 58183183709111574237825467133 else 52528724126514230078452144217)
      else (if x < 15 then 41344908853605742409552691200 else 1724436930889217466185435))))

private def yyP27 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 32882839207488084026582332550 else 31393386941299860698633863258)
      else (if x < 3 then 7071910546467890488285636697 else 232647385240350821595545600))
    else
      (if x < 6 then
        (if x < 5 then 11640939646740326679512315 else 35203977547840921073015427720)
      else (if x < 7 then 48608489373206176040189167183 else 38014367763650798593450455052)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 36510645896938728656051097600 else 13058738433986318317774570)
      else (if x < 11 then 53973001182381029437367960715 else 59053611481073046674963696283))
    else
      (if x < 14 then
        (if x < 13 then 9961716500246952008911852157 else 14743204548274943660141875200)
      else (if x < 15 then 11287471066509855766570825 else 50488932445375535211284856910))))

private def yyP28 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 36132377883468717014718089808 else 5138031645328948739195392137)
      else (if x < 3 then 53433978154923972175722086400 else 5740298176675453171182205))
    else
      (if x < 6 then
        (if x < 5 then 34440301372158947522007849180 else 37873229939297249290635708883)
      else (if x < 7 then 21095354165525902383404565992 else 41337589186014869988237619200)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 4676895790079314809366085 else 3385049727705774866186659150)
      else (if x < 11 then 25590541997843791914538633383 else 31248537271225468273230379097))
    else
      (if x < 14 then
        (if x < 13 then 240675408296283013049241600 else 10460462790584747379365465)
      else (if x < 15 then 3300141768575844058743019070 else 45223497942969262974926061933))))

private def yyP29 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 45262489798352484899741757452 else 24412297145629518933154201600)
      else (if x < 3 then 4796730697492097203099595 else 7556151312599933617229056190))
    else
      (if x < 6 then
        (if x < 5 then 45997211043397995878907118158 else 48650175427812927584028753932)
      else (if x < 7 then 38922075117596326642642227200 else 7745523266240163998967100)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 37913152672915942151382495885 else 1315313125216642791970441308)
      else (if x < 11 then 2713568692939230378796135787 else 41336809995270689995533926400))
    else
      (if x < 14 then
        (if x < 13 then 3969814268028023358649105 else 43628138696505541448080271030)
      else
        (if x < 15 then 29652532925181237532576189383 else 25926807314100578293195387767))))

private def yyP30 (x : ℕ) : ℕ :=
  (if x < 2 then (if x < 1 then 41347978392382657265121587200 else 1725675969570177646306110)
  else
    (if x < 3 then 22244293753084701911863306375
    else (if x < 4 then 31876957412965523467605642258 else 251783257)))

private def yy (n : ℕ) : ℕ :=
  let j := n / 8 % 16;
  let s := n / 128;
  let v :=
    (if s < 15 then
      (if s < 7 then
        (if s < 3 then (if s < 1 then yyP0 j else (if s < 2 then yyP1 j else yyP2 j))
        else
          (if s < 5 then (if s < 4 then yyP3 j else yyP4 j)
          else (if s < 6 then yyP5 j else yyP6 j)))
      else
        (if s < 11 then
          (if s < 9 then (if s < 8 then yyP7 j else yyP8 j)
          else (if s < 10 then yyP9 j else yyP10 j))
        else
          (if s < 13 then (if s < 12 then yyP11 j else yyP12 j)
          else (if s < 14 then yyP13 j else yyP14 j))))
    else
      (if s < 23 then
        (if s < 19 then
          (if s < 17 then (if s < 16 then yyP15 j else yyP16 j)
          else (if s < 18 then yyP17 j else yyP18 j))
        else
          (if s < 21 then (if s < 20 then yyP19 j else yyP20 j)
          else (if s < 22 then yyP21 j else yyP22 j)))
      else
        (if s < 27 then
          (if s < 25 then (if s < 24 then yyP23 j else yyP24 j)
          else (if s < 26 then yyP25 j else yyP26 j))
        else
          (if s < 29 then (if s < 28 then yyP27 j else yyP28 j)
          else (if s < 30 then yyP29 j else yyP30 j)))));
  (v >>> (12 * (n % 8))) % 4096

private def szP0 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 44049201668160 else 69877366849)
      else (if x < 3 then 5086315287169 else 4399139655681))
    else
      (if x < 6 then (if x < 5 then 4472151478346 else 44049201668160)
      else (if x < 7 then 69961252929 else 4742717903489)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4399139655681 else 4477520187466)
      else (if x < 11 then 22058969112640 else 69961252929))
    else
      (if x < 14 then (if x < 13 then 5086315287169 else 4399139655681)
      else (if x < 15 then 4477520187461 else 22058969112640))))

private def szP1 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 69877366849 else 4742717904449)
      else (if x < 3 then 4399138344961 else 4472151478341))
    else
      (if x < 6 then (if x < 5 then 22058969174080 else 69877366849)
      else (if x < 7 then 4742717903169 else 4399143587841)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4472151478341 else 22058969092160)
      else (if x < 11 then 70212911169 else 4742717903169))
    else
      (if x < 14 then (if x < 13 then 4399138344961 else 4493626314821)
      else (if x < 15 then 22058969092160 else 69877366849))))

private def szP2 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 6117107437889 else 4399138344961)
      else (if x < 3 then 4472151478341 else 110019899314240))
    else
      (if x < 6 then (if x < 5 then 69877366849 else 4742717903169)
      else (if x < 7 then 4399138344961 else 4472151478361)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 22058969092160 else 69877366849)
      else (if x < 11 then 4742717904449 else 4399138344961))
    else
      (if x < 14 then (if x < 13 then 4472151478341 else 22058969174080)
      else (if x < 15 then 69877366849 else 4742717903169))))

private def szP3 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4399143587841 else 4472151478341)
      else (if x < 3 then 22058969092160 else 70212911169))
    else
      (if x < 6 then (if x < 5 then 4742717903169 else 4399138344961)
      else (if x < 7 then 4493626314821 else 22058969092160)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 69877366849 else 6117107437889)
      else (if x < 11 then 4399138344961 else 4472151478341))
    else
      (if x < 14 then (if x < 13 then 110019899314240 else 69877366849)
      else (if x < 15 then 4742717903169 else 4399138344961))))

private def szP4 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4472151478361 else 22058969092160)
      else (if x < 3 then 69877366849 else 4742717904449))
    else
      (if x < 6 then (if x < 5 then 4399138344961 else 4472151478341)
      else (if x < 7 then 22058969174080 else 69877366849)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4742717903169 else 4399143587841)
      else (if x < 11 then 4472151478341 else 22058969092160))
    else
      (if x < 14 then (if x < 13 then 70212911169 else 4742717903169)
      else (if x < 15 then 4399138344961 else 4493626314821))))

private def szP5 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 22058969092160 else 69877366849)
      else (if x < 3 then 6117107437889 else 4399138344961))
    else
      (if x < 6 then (if x < 5 then 4472151478341 else 110019899314240)
      else (if x < 7 then 69877366849 else 4742717903169)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4399138344961 else 4472151478361)
      else (if x < 11 then 22058969092160 else 69877366849))
    else
      (if x < 14 then (if x < 13 then 4742717904449 else 4399138344961)
      else (if x < 15 then 4472151478341 else 22058969276480))))

private def szP6 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 69877366849 else 4742717903169)
      else (if x < 3 then 4399150141441 else 4472151478341))
    else
      (if x < 6 then (if x < 5 then 22058969092160 else 70212911169)
      else (if x < 7 then 4742717903169 else 4399138344961)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4520469860421 else 22058969092160)
      else (if x < 11 then 69877366849 else 7835094356289))
    else
      (if x < 14 then (if x < 13 then 4399138344961 else 4472151478341)
      else (if x < 15 then 219971062091840 else 69877366849))))

private def szP7 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4742717903169 else 4399138344961)
      else (if x < 3 then 4472151478386 else 22058969092160))
    else
      (if x < 6 then (if x < 5 then 69877366849 else 4742717904449)
      else (if x < 7 then 4399138344961 else 4472151478341)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 22058969276480 else 69877366849)
      else (if x < 11 then 4742717903169 else 4399150141441))
    else
      (if x < 14 then (if x < 13 then 4472151478341 else 22058969092160)
      else (if x < 15 then 70632341569 else 4742717903169))))

private def szP8 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4399138344961 else 4520469860421)
      else (if x < 3 then 22058969092160 else 69877366849))
    else
      (if x < 6 then (if x < 5 then 6117107437889 else 4399138344961)
      else (if x < 7 then 4472151478341 else 219971062091840)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 69877366849 else 4742717903169)
      else (if x < 11 then 4399138344961 else 4472151478386))
    else
      (if x < 14 then (if x < 13 then 22058969092160 else 69877366849)
      else (if x < 15 then 4742717906049 else 4399138344961))))

private def szP9 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4472151478341 else 22058969276480)
      else (if x < 3 then 69877366849 else 4742717903169))
    else
      (if x < 6 then (if x < 5 then 4399143587841 else 4472151478341)
      else (if x < 7 then 22058969092160 else 70632341569)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4742717903169 else 4399138344961)
      else (if x < 11 then 4520469860421 else 22058969092160))
    else
      (if x < 14 then (if x < 13 then 69877366849 else 7835094356289)
      else (if x < 15 then 4399138344961 else 4472151478341))))

private def szP10 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 219971062091840 else 69877366849)
      else (if x < 3 then 4742717903169 else 4399138344961))
    else
      (if x < 6 then (if x < 5 then 4472151478361 else 22058969092160)
      else (if x < 7 then 69877366849 else 4742717906049)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4399138344961 else 4472151478341)
      else (if x < 11 then 22058969276480 else 69877366849))
    else
      (if x < 14 then (if x < 13 then 4742717903169 else 4399150141441)
      else (if x < 15 then 4472151478341 else 22058969092160))))

private def szP11 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 70632341569 else 4742717903169)
      else (if x < 3 then 4399138344961 else 4493626314821))
    else
      (if x < 6 then (if x < 5 then 22058969092160 else 69877366849)
      else (if x < 7 then 7835094356289 else 4399138344961)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4472151478341 else 219971062091840)
      else (if x < 11 then 69877366849 else 4742717903169))
    else
      (if x < 14 then (if x < 13 then 4399138344961 else 4472151478386)
      else (if x < 15 then 22058969092160 else 69877366849))))

private def szP12 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4742717906049 else 4399138344961)
      else (if x < 3 then 4472151478341 else 22058969174080))
    else
      (if x < 6 then (if x < 5 then 69877366849 else 4742717903169)
      else (if x < 7 then 4399150141441 else 4472151478341)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 22058969092160 else 70632341569)
      else (if x < 11 then 4742717903169 else 4399138344961))
    else
      (if x < 14 then (if x < 13 then 4520469860421 else 22058969092160)
      else (if x < 15 then 69877366849 else 7835094356289))))

private def szP13 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4399138344961 else 4472151478341)
      else (if x < 3 then 110019899314240 else 69877366849))
    else
      (if x < 6 then (if x < 5 then 4742717903169 else 4399138344961)
      else (if x < 7 then 4472151478386 else 22058969092160)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 69877366849 else 4742717906049)
      else (if x < 11 then 4399138344961 else 4472151478341))
    else
      (if x < 14 then (if x < 13 then 22058969276480 else 69877366849)
      else (if x < 15 then 4742717903169 else 4399150141441))))

private def szP14 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4472151478341 else 22058969092160)
      else (if x < 3 then 70212911169 else 4742717903169))
    else
      (if x < 6 then (if x < 5 then 4399138344961 else 4520469860421)
      else (if x < 7 then 22058969092160 else 69877366849)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 7835094356289 else 4399138344961)
      else (if x < 11 then 4472151478341 else 219971062091840))
    else
      (if x < 14 then (if x < 13 then 69877366849 else 4742717903169)
      else (if x < 15 then 4399138344961 else 4472151478386))))

private def szP15 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 22058969092160 else 69877366849)
      else (if x < 3 then 4742717904449 else 4399138344961))
    else
      (if x < 6 then (if x < 5 then 4472151478341 else 22058969276480)
      else (if x < 7 then 69877366849 else 4742717903169)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4399150141441 else 4472151478341)
      else (if x < 11 then 22058969092160 else 70632341569))
    else
      (if x < 14 then (if x < 13 then 4742717903169 else 4399138344961)
      else (if x < 15 then 4520469860421 else 22058969092160))))

private def szP16 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 69877366849 else 6117107437889)
      else (if x < 3 then 4399138344961 else 4472151478341))
    else
      (if x < 6 then (if x < 5 then 219971062091840 else 69877366849)
      else (if x < 7 then 4742717903169 else 4399138344961)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4472151478386 else 22058969092160)
      else (if x < 11 then 69877366849 else 4742717906049))
    else
      (if x < 14 then (if x < 13 then 4399138344961 else 4472151478341)
      else (if x < 15 then 22058969276480 else 69877366849))))

private def szP17 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4742717903169 else 4399143587841)
      else (if x < 3 then 4472151478341 else 22058969092160))
    else
      (if x < 6 then (if x < 5 then 70632341569 else 4742717903169)
      else (if x < 7 then 4399138344961 else 4520469860421)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 22058969092160 else 69877366849)
      else (if x < 11 then 7835094356289 else 4399138344961))
    else
      (if x < 14 then (if x < 13 then 4472151478341 else 219971062091840)
      else (if x < 15 then 69877366849 else 4742717903169))))

private def szP18 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4399138344961 else 4472151478361)
      else (if x < 3 then 22058969092160 else 69877366849))
    else
      (if x < 6 then (if x < 5 then 4742717906049 else 4399138344961)
      else (if x < 7 then 4472151478341 else 22058969276480)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 69877366849 else 4742717903169)
      else (if x < 11 then 4399150141441 else 4472151478341))
    else
      (if x < 14 then (if x < 13 then 22058969092160 else 70632341569)
      else (if x < 15 then 4742717903169 else 4399138344961))))

private def szP19 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4493626314821 else 22058969092160)
      else (if x < 3 then 69877366849 else 7835094356289))
    else
      (if x < 6 then (if x < 5 then 4399138344961 else 4472151478341)
      else (if x < 7 then 219971062091840 else 69877366849)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4742717903169 else 4399138344961)
      else (if x < 11 then 4472151478386 else 22058969092160))
    else
      (if x < 14 then (if x < 13 then 69877366849 else 4742717906049)
      else (if x < 15 then 4399138344961 else 4472151478341))))

private def szP20 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 22058969174080 else 69877366849)
      else (if x < 3 then 4742717903169 else 4399150141441))
    else
      (if x < 6 then (if x < 5 then 4472151478341 else 22058969092160)
      else (if x < 7 then 70632341569 else 4742717903169)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4399138344961 else 4520469860421)
      else (if x < 11 then 22058969092160 else 69877366849))
    else
      (if x < 14 then (if x < 13 then 7835094356289 else 4399138344961)
      else (if x < 15 then 4472151478341 else 110019899314240))))

private def szP21 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 69877366849 else 4742717903169)
      else (if x < 3 then 4399138344961 else 4472151478386))
    else
      (if x < 6 then (if x < 5 then 22058969092160 else 69877366849)
      else (if x < 7 then 4742717906049 else 4399138344961)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4472151478341 else 22058969276480)
      else (if x < 11 then 69877366849 else 4742717903169))
    else
      (if x < 14 then (if x < 13 then 4399150141441 else 4472151478341)
      else (if x < 15 then 22058969092160 else 70212911169))))

private def szP22 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4742717903169 else 4399138344961)
      else (if x < 3 then 4520469860421 else 22058969092160))
    else
      (if x < 6 then (if x < 5 then 69877366849 else 7835094356289)
      else (if x < 7 then 4399138344961 else 4472151478341)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 219971062091840 else 69877366849)
      else (if x < 11 then 4742717903169 else 4399138344961))
    else
      (if x < 14 then (if x < 13 then 4472151478386 else 22058969092160)
      else (if x < 15 then 69877366849 else 4742717904449))))

private def szP23 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4399138344961 else 4472151478341)
      else (if x < 3 then 22058969276480 else 69877366849))
    else
      (if x < 6 then (if x < 5 then 4742717903169 else 4399150141441)
      else (if x < 7 then 4472151478341 else 22058969092160)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 70632341569 else 4742717903169)
      else (if x < 11 then 4399138344961 else 4520469860421))
    else
      (if x < 14 then (if x < 13 then 22058969092160 else 69877366849)
      else (if x < 15 then 6117107437889 else 4399138344961))))

private def szP24 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4472151478341 else 219971062091840)
      else (if x < 3 then 69877366849 else 4742717903169))
    else
      (if x < 6 then (if x < 5 then 4399138344961 else 4472151478386)
      else (if x < 7 then 22058969092160 else 69877366849)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4742717906049 else 4399138344961)
      else (if x < 11 then 4472151478341 else 22058969276480))
    else
      (if x < 14 then (if x < 13 then 69877366849 else 4742717903169)
      else (if x < 15 then 4399143587841 else 4472151478341))))

private def szP25 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 22058969092160 else 70632341569)
      else (if x < 3 then 4742717903169 else 4399138344961))
    else
      (if x < 6 then (if x < 5 then 4520469860421 else 22058969092160)
      else (if x < 7 then 69877366849 else 7835094356289)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4399138344961 else 4472151478341)
      else (if x < 11 then 219971062091840 else 69877366849))
    else
      (if x < 14 then (if x < 13 then 4742717903169 else 4399138344961)
      else (if x < 15 then 4472151478361 else 22058969092160))))

private def szP26 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 69877366849 else 4742717906049)
      else (if x < 3 then 4399138344961 else 4472151478341))
    else
      (if x < 6 then (if x < 5 then 22058969276480 else 69877366849)
      else (if x < 7 then 4742717903169 else 4399150141441)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4472151478341 else 22058969092160)
      else (if x < 11 then 70632341569 else 4742717903169))
    else
      (if x < 14 then (if x < 13 then 4399138344961 else 4493626314821)
      else (if x < 15 then 22058969092160 else 69877366849))))

private def szP27 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 7835094356289 else 4399138344961)
      else (if x < 3 then 4472151478341 else 219971062091840))
    else
      (if x < 6 then (if x < 5 then 69877366849 else 4742717903169)
      else (if x < 7 then 4399138344961 else 4472151478386)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 22058969092160 else 69877366849)
      else (if x < 11 then 4742717906049 else 4399138344961))
    else
      (if x < 14 then (if x < 13 then 4472151478341 else 22058969174080)
      else (if x < 15 then 69877366849 else 4742717903169))))

private def szP28 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4399150141441 else 4472151478341)
      else (if x < 3 then 22058969092160 else 70632341569))
    else
      (if x < 6 then (if x < 5 then 4742717903169 else 4399138344961)
      else (if x < 7 then 4520469860421 else 22058969092160)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 69877366849 else 7835094356289)
      else (if x < 11 then 4399138344961 else 4472151478341))
    else
      (if x < 14 then (if x < 13 then 110019899314240 else 69877366849)
      else (if x < 15 then 4742717903169 else 4399138344961))))

private def szP29 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 4472151478386 else 22058969092160)
      else (if x < 3 then 69877366849 else 4742717906049))
    else
      (if x < 6 then (if x < 5 then 4399138344961 else 4472151478341)
      else (if x < 7 then 22058969276480 else 69877366849)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 4742717903169 else 4399150141441)
      else (if x < 11 then 4472151478341 else 22058969092160))
    else
      (if x < 14 then (if x < 13 then 70212911169 else 4742717903169)
      else (if x < 15 then 4399138344961 else 4520469860421))))

private def szP30 (x : ℕ) : ℕ :=
  (if x < 2 then (if x < 1 then 22058969092160 else 69877366849)
  else (if x < 3 then 7835094356289 else (if x < 4 then 4399138344961 else 4165)))

private def sz (n : ℕ) : ℕ :=
  let j := n / 8 % 16;
  let s := n / 128;
  let v :=
    (if s < 15 then
      (if s < 7 then
        (if s < 3 then (if s < 1 then szP0 j else (if s < 2 then szP1 j else szP2 j))
        else
          (if s < 5 then (if s < 4 then szP3 j else szP4 j)
          else (if s < 6 then szP5 j else szP6 j)))
      else
        (if s < 11 then
          (if s < 9 then (if s < 8 then szP7 j else szP8 j)
          else (if s < 10 then szP9 j else szP10 j))
        else
          (if s < 13 then (if s < 12 then szP11 j else szP12 j)
          else (if s < 14 then szP13 j else szP14 j))))
    else
      (if s < 23 then
        (if s < 19 then
          (if s < 17 then (if s < 16 then szP15 j else szP16 j)
          else (if s < 18 then szP17 j else szP18 j))
        else
          (if s < 21 then (if s < 20 then szP19 j else szP20 j)
          else (if s < 22 then szP21 j else szP22 j)))
      else
        (if s < 27 then
          (if s < 25 then (if s < 24 then szP23 j else szP24 j)
          else (if s < 26 then szP25 j else szP26 j))
        else
          (if s < 29 then (if s < 28 then szP27 j else szP28 j)
          else (if s < 30 then szP29 j else szP30 j)))));
  (v >>> (6 * (n % 8))) % 64

private def rankVP0 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 444988593705579216105394176 else 231400595524284913422401)
      else (if x < 3 then 831996062765739797699985422 else 1779538861823103246287241268))
    else
      (if x < 6 then
        (if x < 5 then 193437684267601415138209817 else 1083287259362093785153880064)
      else (if x < 7 then 37827370611255113986087 else 448644415542525062918195)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 1740853232147364791877369936 else 1508918940851700402734903354)
      else (if x < 11 then 1857320904815744263187906560 else 28414911853592880168963))
    else
      (if x < 14 then
        (if x < 13 then 851371894398544643063267378 else 909112312062109926819889170)
      else (if x < 15 then 1470365509750761020448575585 else 4893849776987707406882476032))))

private def rankVP1 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 675818438852856874766668 else 7004001500099870730017935658)
      else (if x < 3 then 1837567328943397224249819441 else 5669149383339593927378956721))
    else
      (if x < 6 then
        (if x < 5 then 6055211921394753103270596608 else 571579355294765127475648)
      else (if x < 7 then 5301858015624721649919209598 else 6267071563027128742680986044)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 3715364421680211558995968223 else 929456171287335608722931712)
      else (if x < 11 then 184175885592056635572408 else 1220240689259176636940046835))
    else
      (if x < 14 then
        (if x < 13 then 8917037199440737276232990941 else 9091174659521353708422385802)
      else (if x < 15 then 3251434326155480985858920448 else 935406793376617129455857))))

private def rankVP2 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 369770876386424891775013086 else 5396645002975688521175531949)
      else (if x < 3 then 1316005980084369751537230263 else 9265670273473670430754439168))
    else
      (if x < 6 then
        (if x < 5 then 1771410945854168270131202 else 8028042366901271037941395586)
      else (if x < 7 then 715684389659164041839378820 else 2998551859189722316821012960)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 6656128334070000556405772288 else 1856097567433072684654828)
      else (if x < 11 then 3540367935899282345033601491 else 1257282899685627042985935234))
    else
      (if x < 14 then
        (if x < 13 then 1992739646410315103545327690 else 853175785442238011876749312)
      else (if x < 15 then 524455969578755876954381 else 8763380533280627636476833907))))

private def rankVP3 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 2379166301234532840323940585 else 3135538515143465081721242005)
      else (if x < 3 then 6191079127534766899428298752 else 991716697327381308244331))
    else
      (if x < 6 then
        (if x < 5 then 2941335869756939511228772636 else 1373339971008404008223113427)
      else (if x < 7 then 3655792237768262652852740506 else 1548789813139907999600074752)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 458348652970922459894089 else 157037905909833644302868781)
      else (if x < 11 then 3094850334612752431524610177 else 7698723047858337731188060510))
    else
      (if x < 14 then
        (if x < 13 then 9421116411063736953911791616 else 2153704653071726206705680)
      else (if x < 15 then 6384337697259662131457597469 else 4003962375794889714749669664))))

private def rankVP4 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 4160405339605189445644550632 else 8435615194502984870842015744)
      else (if x < 3 then 963776751686725587816597 else 8628387036482419139406631099))
    else
      (if x < 6 then
        (if x < 5 then 676998494766435216658530769 else 6848640799927321549977817254)
      else (if x < 7 then 4372580797612970121017950208 else 482056103548664574595162)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 3520632968064875294727970921 else 7408297882620635588270751777)
      else (if x < 11 then 2553539800178034222763274376 else 2729088647077113451000741888))
    else
      (if x < 14 then
        (if x < 13 then 1794506319509785569665117 else 4623740203598461521977598036)
      else (if x < 15 then 2533908641366642249886073033 else 6576623140232244486402199784))))

private def rankVP5 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 8550420645956560326237184000 else 2021340151309838823960992)
      else (if x < 3 then 427875264432048907817853310 else 773712854416161469175431468))
    else
      (if x < 6 then
        (if x < 5 then 5746813248454994315413397766 else 9576567270890557382503043072)
      else (if x < 7 then 311775403017323339153413 else 4721285494443579366315467131)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 7311583706414599270341542076 else 5726327588035668732293468656)
      else (if x < 11 then 1491408337999801000676790272 else 2191280698047997501661246))
    else
      (if x < 14 then
        (if x < 13 then 5164753459599695509417038162 else 483570870938038780997664864)
      else
        (if x < 15 then 22113076856007888384841262309 else 16501705211959277089192906752))))

private def rankVP6 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 9781029325792112272414586 else 15707844887875708029715026466)
      else (if x < 3 then 12456774088788690233068619571 else 11069501231079746467362576654))
    else
      (if x < 6 then
        (if x < 5 then 37884708150276275220571807744 else 7787187638071585406600436)
      else (if x < 7 then 36364857228025180651694724945 else 23424149515084429473922155138)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 761766002706623298632417773 else 36625715801209613620594290688)
      else (if x < 11 then 10896354547276617270092289 else 19523859901030617520317866896))
    else
      (if x < 14 then
        (if x < 13 then 46229324282332340247039314342 else 23183686377160517557072695914)
      else (if x < 15 then 28540646593302331291897606144 else 7917406080642850028606452))))

private def rankVP7 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 22192974733521735549074400512 else 40581222044359151526692783698)
      else (if x < 3 then 26617856953088067258313298845 else 3164193327884776996350627840))
    else
      (if x < 6 then
        (if x < 5 then 10692268498577905681719715 else 31742609573548174351248564711)
      else (if x < 7 then 47699378189118172165650251932 else 16333495719864487657010574110)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 11287693154726994922788499456 else 200198125047691968258678)
      else (if x < 11 then 10414407440832800660905989161 else 8568868849893276679401374799))
    else
      (if x < 14 then
        (if x < 13 then 10854574367396545166069268978 else 34393845120838082575433162752)
      else (if x < 15 then 5899363710207342597282194 else 8087364912208991577833879628))))

private def rankVP8 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 44314385751184052239625879714 else 34050629316396163472880289057)
      else (if x < 3 then 13696595908876415175878426624 else 979799138845255441039960))
    else
      (if x < 6 then
        (if x < 5 then 398544474421643758748139592 else 24932887748385487247797912742)
      else (if x < 7 then 21227525932572026942675702288 else 17960930622280658295576420352)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 8293831417083444343416332 else 39817300393139728262150386273)
      else (if x < 11 then 4777677057363187575669392207 else 17527974673597898679237080518))
    else
      (if x < 14 then
        (if x < 13 then 34879039942856811388531138560 else 4974959529646658497216837)
      else
        (if x < 15 then 15657559045083950747400042206 else 28143793579089362398404937446))))

private def rankVP9 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 33916949644906749025590051699 else 14857896662900910557259145216)
      else (if x < 3 then 7468018552933281559188902 else 43931581918027344903152284134))
    else
      (if x < 6 then
        (if x < 5 then 34507579644239558931545851210 else 31965337496253960052940326637)
      else (if x < 7 then 39517943320377257435683008512 else 9210418072745602273383029)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 20432355586841635898909873511 else 45861810143382093890630713925)
      else (if x < 11 then 37317043625977131700674793610 else 3251004591342944194369044480))
    else
      (if x < 14 then
        (if x < 13 then 7827123061232184758833396 else 19543236889043800482095448646)
      else
        (if x < 15 then 33656495377619982460336997141 else 38243553620864574447829873528))))

private def rankVP10 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 18015044220015039387090079744 else 1352902746713326665942565)
      else (if x < 3 then 46735132165285889223794009653 else 46384068353938950307656500497))
    else
      (if x < 6 then
        (if x < 5 then 31260523312795352735846283693 else 26078012752704220685376204800)
      else (if x < 7 then 3560874171996632456411328 else 42078568805265961200700245896)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 38221399695805944390460901174 else 17667743176948737856789251671)
      else (if x < 11 then 30911482351767943257789702144 else 6948032355608160490518297))
    else
      (if x < 14 then
        (if x < 13 then 17489111792250698708781262375 else 39323939763981597115049574543)
      else (if x < 15 then 20739606929101626716955566934 else 6079319602607453612271665152))))

private def rankVP11 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 5286102703230630977499944 else 22284144676276365527981553810)
      else (if x < 3 then 27679566220001447592274692170 else 10619296982021877115443455911))
    else
      (if x < 6 then
        (if x < 5 then 1536341655065799456485036032 else 6881918249473694363088724)
      else (if x < 7 then 29908401779589372571224563923 else 20696810683254126480461923894)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 25288636223934515241126188902 else 28714925528315806580412637184)
      else (if x < 11 then 11171016464993036208432093 else 45156772148881402698981094766))
    else
      (if x < 14 then
        (if x < 13 then 21605923244402173422812004550 else 11133239179387602683062781389)
      else (if x < 15 then 27748767124714395979134107648 else 7853709575049130603996289))))

private def rankVP12 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 8713092537984527739492398154 else 26983227051038854735078621560)
      else (if x < 3 then 24433356954632715885549842596 else 4340785104058475191914684416))
    else
      (if x < 6 then
        (if x < 5 then 11622127142867616611866213 else 33545369913918257983755777466)
      else (if x < 7 then 25029601678915260223143807321 else 30782010144929830843208639048)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 32676065423259224103815745536 else 6093011867421714724323872)
      else (if x < 11 then 13260070555653032988238624714 else 39498026704266812271001339967))
    else
      (if x < 14 then
        (if x < 13 then 4821122325389287170216879859 else 8501411927134956662112534528)
      else (if x < 15 then 11036345246736362922242472 else 30391985202317722428212651276))))

private def rankVP13 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 37699144772115553994280010388 else 33994645934941074738815255237)
      else (if x < 3 then 47978950679819988184605220864 else 2014140659656343407026186))
    else
      (if x < 6 then
        (if x < 5 then 34574576925136348678822367521 else 24894201243375165666043625569)
      else (if x < 7 then 12675124581830585408611648426 else 40118581113753927484805935104)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 3891328582294395099142160 else 13985085580478122912972080901)
      else (if x < 11 then 46151954836371590838912813464 else 1034602230975732469191718668))
    else
      (if x < 14 then
        (if x < 13 then 37805032382527474405785276416 else 9361370383374993393820453)
      else
        (if x < 15 then 36972918480788296581885936071 else 40697279345341890326092055181))))

private def rankVP14 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 9311937902667591520599327489 else 16617086792043538230655533056)
      else (if x < 3 then 11617042998901138651490523 else 45020546348474257567170618028))
    else
      (if x < 6 then
        (if x < 5 then 32341185736674762815472402983 else 16448683564666314664429688828)
      else (if x < 7 then 26003493809633876382693453824 else 8350369644807461624169510)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 19098394733687892460628915547 else 35764862918963799002730988349)
      else (if x < 11 then 10782829968659617551366422697 else 28842391644123366492549230592))
    else
      (if x < 14 then
        (if x < 13 then 9611586466934507095339998 else 11634400693537454592779326080)
      else (if x < 15 then 8859010163572185046393553773 else 35503488275272270522156651437))))

private def rankVP15 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 11887377029215012450731991040 else 5546156964743237873080694)
      else (if x < 3 then 10508929546673180785405273462 else 45958524906391688570690601476))
    else
      (if x < 6 then
        (if x < 5 then 44566682046346525106728846661 else 32578978290764156119062659072)
      else (if x < 7 then 11340775887623430561769605 else 31686309574526690274782315372)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 36809374105307629059452176800 else 9116308526142473606419052095)
      else (if x < 11 then 13157131651953488605747195904 else 10201471862294686789657476))
    else
      (if x < 14 then
        (if x < 13 then 16762401565832535522472719370 else 3907248535524215746436530247)
      else (if x < 15 then 2328548053954939415031898427 else 5040040076328954804637962240))))

private def rankVP16 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 10003610994914129890124924 else 185812358260001520595141039)
      else (if x < 3 then 12553487884441636733336946739 else 8845505147415418873474031696))
    else
      (if x < 6 then
        (if x < 5 then 18262675673101974900824743936 else 9988009497988801828394486)
      else (if x < 7 then 31161627540413106834952843334 else 22398978431217916840127758643)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 26432994251296758613772580310 else 43621561734934567089992130560)
      else (if x < 11 then 11395590637129878907730202 else 45670296457704399532822720630))
    else
      (if x < 14 then
        (if x < 13 then 26402940295238104866923481165 else 10891681105589280554443330971)
      else (if x < 15 then 36180566647272270722637373440 else 6571285303884146034631102))))

private def rankVP17 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 13976894048976558693687120267 else 11489633202078758808145887496)
      else (if x < 3 then 28280743588588801135173087457 else 20215515885242277654551142400))
    else
      (if x < 6 then
        (if x < 5 then 1460989314474312818169538 else 31223056824950844769259786534)
      else (if x < 7 then 5435332937395039206897615339 else 5614069059015211920318908058)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 41984336164632957175272562688 else 4336663709549001720558259)
      else (if x < 11 then 19117771491116592325731501073 else 21277095399536515231745312520))
    else
      (if x < 14 then
        (if x < 13 then 25862038128921351955678904760 else 18328826583022019867931983872)
      else (if x < 15 then 3051687901775927175685647 else 38110844157898576312067187537))))

private def rankVP18 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 14661853588977082972436955794 else 38211918766686867136400329141)
      else (if x < 3 then 36754820578531872189485088768 else 10456681442450122801084161))
    else
      (if x < 6 then
        (if x < 5 then 22786472650773361605341823263 else 36480546411234567626548054173)
      else (if x < 7 then 45920270535308750778401867803 else 975702306156177067306885120)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 6523649865927447893705423 else 38754188209820973547543123305)
      else (if x < 11 then 16305993321824738191062599235 else 17067059776492014541579925411))
    else
      (if x < 14 then
        (if x < 13 then 36082190308199553065323155456 else 9588210855493209835554675)
      else
        (if x < 15 then 32874112281145312886337315920 else 36577259630786772988711667696))))

private def rankVP19 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 28221204978341319432616153948 else 40238288381400274443973664768)
      else (if x < 3 then 3858973642620942889998621 else 30450074212696181493788037691))
    else
      (if x < 6 then
        (if x < 5 then 8317410821181133827149400415 else 12906657938923331494124594497)
      else (if x < 7 then 29016661134403875904324841472 else 1300119028893991652606969)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 36307666441497036119805174510 else 39207884861537977266184652859)
      else (if x < 11 then 20026226166853231965340943837 else 38406232137428206544493268992))
    else
      (if x < 14 then
        (if x < 13 then 2235246818362856106865237 else 38725825228238500526378678232)
      else (if x < 15 then 25242373766467021235585811167 else 3374226925131603110488646247))))

private def rankVP20 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 23697321415147622892234657792 else 11202351727237975437812251)
      else (if x < 3 then 3559292357257850754421777759 else 3945936433988505273790104856))
    else
      (if x < 6 then
        (if x < 5 then 27108986033994781051641665173 else 11420481377219194048684204032)
      else (if x < 7 then 10385617640467951844558444 else 24051239308044053007321793316)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 46461438688373772718107002853 else 22442321198760814143732187817)
      else (if x < 11 then 47222701466582877956655423488 else 8493289228478126590612328))
    else
      (if x < 14 then
        (if x < 13 then 29966520036127743526997051095 else 25339087606711323468408817285)
      else
        (if x < 15 then 21631958633457485457786413317 else 48125948503363867955328438272))))

private def rankVP21 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 3708319175546711511969816 else 24034878182831176260253980824)
      else (if x < 3 then 42496162859360574474693904343 else 21568102124984054041765036986))
    else
      (if x < 6 then
        (if x < 5 then 1471210776938500945720197120 else 10782413921418595284555335)
      else (if x < 7 then 43990522214516055088616571038 else 44391758739375537034302062958)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 27333507247255432241624475856 else 7856738066425998823414841344)
      else (if x < 11 then 8936987893687477569214773 else 6986373410998999778665808237))
    else
      (if x < 14 then
        (if x < 13 then 17679332787892880943114881089 else 7573199825917591592174896975)
      else (if x < 15 then 46638837518833869009207267328 else 3872349286997469703529166))))

private def rankVP22 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 6468203453395977086402701408 else 39285254907698563096313332173)
      else (if x < 3 then 35965714241489576168484758550 else 15400609908804745173901983744))
    else
      (if x < 6 then
        (if x < 5 then 5322690707377886699951690 else 19640069993758230679214733095)
      else (if x < 7 then 23385463056173151466175858479 else 47744363215825576834133325947)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 29156174007854863606226259968 else 11310485761401298338169850)
      else (if x < 11 then 2970954823274186610539466852 else 26460968783111795505706828114))
    else
      (if x < 14 then
        (if x < 13 then 42481055084240277467471786941 else 22564180132676455688234729472)
      else (if x < 15 then 392266669791521987495854 else 40514363124316029014236702980))))

private def rankVP23 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 44217671622537897762724250475 else 23487735185819285206107936621)
      else (if x < 3 then 2631156211366981021579010048 else 10913455318788734444065952))
    else
      (if x < 6 then
        (if x < 5 then 1692935963956085649427251986 else 13791427663136696386646443358)
      else (if x < 7 then 7397427885160790075433070643 else 43160011802306420440936484864)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 2456765470681432915412943 else 27553570319376476932983638362)
      else (if x < 11 then 10870663457306125236881590656 else 19911061301070087809037473610))
    else
      (if x < 14 then
        (if x < 13 then 43742454316944670961298731008 else 7448169830264120165828255)
      else (if x < 15 then 456650569944028845700403992 else 2108369217742145937456759243))))

private def rankVP24 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 45787697478023419167708911649 else 18576930273481865219327430656)
      else (if x < 3 then 124775531123869597791762 else 20409153132642198316765161403))
    else
      (if x < 6 then
        (if x < 5 then 40000940048353157733563762857 else 35306628980915869564924745190)
      else (if x < 7 then 4954858029737821904663724032 else 6254086177452316674049883)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 26390237498931562696983606275 else 24662087011356166492549808164)
      else (if x < 11 then 39136912406580338369600272322 else 6212929517367069341526835200))
    else
      (if x < 14 then
        (if x < 13 then 6143974393293522561062862 else 35249271245129343173273223474)
      else
        (if x < 15 then 39710795644368299047537084092 else 26542000673055956821130441930))))

private def rankVP25 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 893745636304019165256577024 else 5758375100253884581605556)
      else (if x < 3 then 39867173207567054417986938586 else 12398745035672190787138879889))
    else
      (if x < 6 then
        (if x < 5 then 23216161237596766834333745743 else 33296867721088349877243682816)
      else (if x < 7 then 1781234102543010712098007 else 19659443925376504859521099130)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 8897695538616268917110210720 else 13492103777303203891448793482)
      else (if x < 11 then 18630566911504262986983845888 else 5221043733726501248669177))
    else
      (if x < 14 then
        (if x < 13 then 27532932028319865733626487094 else 34178753589090202794590208117)
      else
        (if x < 15 then 45170616780887930393256323517 else 45497342370609634902010425344))))

private def rankVP26 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 5305731069187656693363926 else 3467735758065310676180288685)
      else (if x < 3 then 34720350313085317671502741620 else 24821982644084604408164569165))
    else
      (if x < 6 then
        (if x < 5 then 20351581430331290337971712000 else 6099152084082668156209374)
      else (if x < 7 then 8768112550869531263830398223 else 44546501403035624570877903262)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 15309446286335876805046808983 else 14845486283358029598290325504)
      else (if x < 11 then 1838782097221920370303333 else 41537579138038747730892097951))
    else
      (if x < 14 then
        (if x < 13 then 43560017366835269756577122198 else 45842573847682576201527675244)
      else (if x < 15 then 31569685791982878831791276032 else 1308368983957361917800778))))

private def rankVP27 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 30024608815922077087784072199 else 45262184284499417172138787575)
      else (if x < 3 then 2458956359373862047322497821 else 29330443498135479395761893376))
    else
      (if x < 6 then
        (if x < 5 then 3003731901624920293913571 else 25729282075270038575326413009)
      else (if x < 7 then 7505012910410695174483084732 else 27004260489356571367312352749)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 47148753929505793884914393088 else 9135775737531222256382101)
      else (if x < 11 then 17472804056526914825836327280 else 23520863296854653251117647019))
    else
      (if x < 14 then
        (if x < 13 then 31588065717314111151057618063 else 43085714810530770451143180288)
      else (if x < 15 then 10773248024164260520630314 else 22890092186964291581904348421))))

private def rankVP28 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 32186441690555779115665850582 else 25358728207712975882191224969)
      else (if x < 3 then 41442232104727736583841775616 else 2640968894930065752023133))
    else
      (if x < 6 then
        (if x < 5 then 34629172426558773498434767063 else 6034958541312107211292411788)
      else (if x < 7 then 40044413376596460413940185272 else 38534751340967785792408068096)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 5465738237075021815711116 else 29541051814695777530809727040)
      else (if x < 11 then 12940344815514691337331933214 else 9230637535332749118966225110))
    else
      (if x < 14 then
        (if x < 13 then 48284988362184973965153423360 else 5879445922619218460516365)
      else
        (if x < 15 then 13270833977177237109424137852 else 10793290908665637878483649879))))

private def rankVP29 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 30492422014049449628435211210 else 10194394478268911772205772800)
      else (if x < 3 then 5640918685281363904173093 else 24478349500683052529167041580))
    else
      (if x < 6 then
        (if x < 5 then 42670248266765185876100121301 else 6254562168020064457964482817)
      else (if x < 7 then 27225788648723177582431940608 else 8507768898013532992509264)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 26336511329146773626645393684 else 45900498170129162253283361742)
      else (if x < 11 then 5822887112501716647369589058 else 27317534784867309781028962304))
    else
      (if x < 14 then
        (if x < 13 then 8637233211421468804974362 else 15111847599363724491499549726)
      else (if x < 15 then 46268009703333808997683691892 else 4262739673838042695187759151))))

private def rankVP30 (x : ℕ) : ℕ :=
  (if x < 2 then (if x < 1 then 6713136742204604950424117248 else 2304584476919656168945673)
  else
    (if x < 3 then 19214601772326439986418485392
    else (if x < 4 then 11025405890768646268556148936 else 41461561018)))

private def rankV (n : ℕ) : ℕ :=
  let j := n / 8 % 16;
  let s := n / 128;
  let v :=
    (if s < 15 then
      (if s < 7 then
        (if s < 3 then (if s < 1 then rankVP0 j else (if s < 2 then rankVP1 j else rankVP2 j))
        else
          (if s < 5 then (if s < 4 then rankVP3 j else rankVP4 j)
          else (if s < 6 then rankVP5 j else rankVP6 j)))
      else
        (if s < 11 then
          (if s < 9 then (if s < 8 then rankVP7 j else rankVP8 j)
          else (if s < 10 then rankVP9 j else rankVP10 j))
        else
          (if s < 13 then (if s < 12 then rankVP11 j else rankVP12 j)
          else (if s < 14 then rankVP13 j else rankVP14 j))))
    else
      (if s < 23 then
        (if s < 19 then
          (if s < 17 then (if s < 16 then rankVP15 j else rankVP16 j)
          else (if s < 18 then rankVP17 j else rankVP18 j))
        else
          (if s < 21 then (if s < 20 then rankVP19 j else rankVP20 j)
          else (if s < 22 then rankVP21 j else rankVP22 j)))
      else
        (if s < 27 then
          (if s < 25 then (if s < 24 then rankVP23 j else rankVP24 j)
          else (if s < 26 then rankVP25 j else rankVP26 j))
        else
          (if s < 29 then (if s < 28 then rankVP27 j else rankVP28 j)
          else (if s < 30 then rankVP29 j else rankVP30 j)))));
  (v >>> (12 * (n % 8))) % 4096

private def orderVP0 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 213214847858151208654409791 else 986559123537472548881535030)
      else (if x < 3 then 135428140160019077284483091 else 2070115555455095273372647441))
    else
      (if x < 6 then
        (if x < 5 then 928823515866930422120222837 else 2147529294230928570355949571)
      else (if x < 7 then 522359848448745194223886365 else 1141802220052421872885907503)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 638752137367060990497161332 else 406572183881333580595802130)
      else (if x < 11 then 1663689799548558325152260160 else 1199429154461370620148391940))
    else
      (if x < 14 then
        (if x < 13 then 1702937574237531648339411031 else 2186625990075551684231376909)
      else (if x < 15 then 2670314405913551303239581734 else 9886392292311839617719881791))))

private def orderVP1 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 8240114473606021972871295405 else 2264318318546308939610038791)
      else (if x < 3 then 8841233657372356057543143666 else 4313934417714361186446213702))
    else
      (if x < 6 then
        (if x < 5 then 9403294460476552371106582881 else 6809742310865972825434751130)
      else (if x < 7 then 5979630961249489117518340573 else 4508968164905872898704982507)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 1238700719774532106058608708 else 9748986113582324185111609615)
      else (if x < 11 then 4856656601971824504929509837 else 5147341744064002694381264990))
    else
      (if x < 14 then
        (if x < 13 then 9788271351231737396936114260 else 4488038618284173595626553818)
      else (if x < 15 then 2960267984614465449930662245 else 3755093921512481272580616615))))

private def orderVP2 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 1007120851457425623429497308 else 9615135122713148230649176241)
      else (if x < 3 then 6637338145020061179722547822 else 7951048765437334329389027536))
    else
      (if x < 6 then
        (if x < 5 then 5689072728135577036003713603 else 11431749518964760153109651532)
      else (if x < 7 then 5784866168654220359590314393 else 8145586404882399514017980497)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 10969462687059509018420982349 else 12052655432286972888528470023)
      else (if x < 11 then 7216418369497822503002669259 else 10136881463549932916505821762))
    else
      (if x < 14 then
        (if x < 13 then 3327186385676883060412391605 else 11955313417553107381762285865)
      else (if x < 15 then 10174593731299375664046486062 else 2109457869770785584681468398))))

private def orderVP3 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 2399637841899335221666668835 else 9594087889378727047203004697)
      else (if x < 3 then 2014254609716040821856580123 else 5648890112963150878230798647))
    else
      (if x < 6 then
        (if x < 5 then 9848004643228865757976846753 else 11085217341187124809590112322)
      else (if x < 7 then 4277647385762907798471729155 else 11162938053394708866159800834)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 10311769607094842868246634593 else 5474101151968789914502947334)
      else (if x < 11 then 9305763382864099922716225804 else 11047513599532040976840380990))
    else
      (if x < 14 then
        (if x < 13 then 5049508854548896543621472745 else 5205063414040309382733512883)
      else (if x < 15 then 328856847817406097777692848 else 8357545241534351283315585166))))

private def orderVP4 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 1025868498870297869561651757 else 4567742404979885060947898766)
      else (if x < 3 then 5358677063478625684656009745 else 4664083493524476677186449810))
    else
      (if x < 6 then
        (if x < 5 then 156126599871202175536316475 else 406572760412480399679169055)
      else (if x < 7 then 4082283245927584994353914295 else 1199429154496589352697348350)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 5068936481152971538434555991 else 8938443807856968490500194591)
      else (if x < 11 then 1762718442813977728993198567 else 39915739826510871489101317659))
    else
      (if x < 14 then
        (if x < 13 then 42334181905700869584142341784 else 44752623984890867679183365909)
      else (if x < 15 then 56572147669564515483593480082 else 1731245302642905074150191310))))

private def orderVP5 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 59626154983776981316536712166 else 18823231183294792213754413423)
      else (if x < 3 then 55094132657482391317283271259 else 24649101381509928582676560302))
    else
      (if x < 6 then
        (if x < 5 then 13482283751187435107681460530 else 43206400741562593609246160170)
      else (if x < 7 then 36778685991028523408070960172 else 44328312234172047151517639900)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 41091759630063390082892653403 else 36196951481220611258029081607)
      else (if x < 11 then 52799024425011474964611089673 else 30798325400573272215307637172))
    else
      (if x < 14 then
        (if x < 13 then 12277428328946292728806877353 else 17472102781350548970352500927)
      else
        (if x < 15 then 42969767011495539992766617975 else 51790402647201387496232634834))))

private def orderVP6 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 1807425956288598230222381553 else 38069410176174640466654133259)
      else (if x < 3 then 23815440729052515609349740329 else 1376900494644396624453289885))
    else
      (if x < 6 then
        (if x < 5 then 5893646895590847122646649898 else 5835571249620074877567085382)
      else (if x < 7 then 3720193624447601662492539726 else 46082879340313185128701109041)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 16030010029809195613198236607 else 6984854543125573866983908451)
      else (if x < 11 then 33893931261905388337129559295 else 19180757879521680259943213385))
    else
      (if x < 14 then
        (if x < 13 then 5967590928343639479349642650 else 47183197266289870885741486323)
      else (if x < 15 then 30680270942193681971634017027 else 2444120363541018725385447005))))

private def orderVP7 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 47568495544860932155653078038 else 6762666609758189977327448830)
      else (if x < 3 then 22575625346212181852335246145 else 31491035214412269292078176000))
    else
      (if x < 6 then
        (if x < 5 then 13433704364483703886436361640 else 11554267237391873412550644688)
      else (if x < 7 then 45018764825469617585561760966 else 15158497243449392513109363592)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 8791055888341922918491427709 else 47422737532953669448013114082)
      else (if x < 11 then 21113631763278911797441889050 else 39639901506854198983982364783))
    else
      (if x < 14 then
        (if x < 13 then 5736000924601859822867072182 else 51113238865028188025720056724)
      else
        (if x < 15 then 15544720170565901107370541363 else 51813150287905235608751069284))))

private def orderVP8 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 25269842001068943351807595394 else 17351790760760593771797787023)
      else (if x < 3 then 38847065922358561265842271730 else 19846522648580344691961649772))
    else
      (if x < 6 then
        (if x < 5 then 15309522572914269609490847940 else 24165617995749012463528528308)
      else (if x < 7 then 43449326239035038676821182447 else 3599775565665720849385231375)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 25767965875342088094463802400 else 35139499784773539369242945445)
      else (if x < 11 then 38170350764882897816679368915 else 50217623568811350367828060840))
    else
      (if x < 14 then
        (if x < 13 then 57594663637257382940813150424 else 47268617392294106600610410818)
      else
        (if x < 15 then 23088885809982452887349069884 else 20775461840686718457321612122))))

private def orderVP9 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 55411800987189182641679358135 else 13134956247327173278350414270)
      else (if x < 3 then 14880926110421336776496822860 else 4199780510426365805924280823))
    else
      (if x < 6 then
        (if x < 5 then 48017633003665178449514574666 else 58580301861211102897759439907)
      else (if x < 7 then 31998213881385570754806419754 else 34861308093400445027668566127)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 50613183453478482649680890235 else 33038554802949188241905138675)
      else (if x < 11 then 42346313828476853049133426108 else 38770291783910476092096058490))
    else
      (if x < 14 then
        (if x < 13 then 18757783934892992105978959160 else 46258934835282803336700442952)
      else
        (if x < 15 then 50277707603465947113528030143 else 12224693904604727547854598900))))

private def orderVP10 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 41078738395694267455444985065 else 1961669482973473557024048182)
      else (if x < 3 then 4884098694907992145666119326 else 42019896647274006887821861741))
    else
      (if x < 6 then
        (if x < 5 then 31306390672907965463970716397 else 16040630967792474752852115639)
      else (if x < 7 then 34714188418511480927410870760 else 12753405580457124541362337320)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 22716710631356672232645855900 else 52503769407388194721838794910)
      else (if x < 11 then 51403451914530987823593349791 else 47356562463747349415972643233))
    else
      (if x < 14 then
        (if x < 13 then 23184513736960431821055842134 else 51249010612171878947668722292)
      else
        (if x < 15 then 15997463502013002643325970690 else 43881463070676255017988642220))))

private def orderVP11 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 2307856892155090143402300050 else 46737902037876234693890441367)
      else (if x < 3 then 58642570220195414700049023960 else 15262325872009900994579288438))
    else
      (if x < 6 then
        (if x < 5 then 6859994646352125393927596605 else 24510375994278120361176378357)
      else (if x < 7 then 6126177582762763589649258340 else 56638818826099522636566491895)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 57474516528611212150291158890 else 56143598389743384086607546334)
      else (if x < 11 then 17763745717526603998679249418 else 54036322501389582893482215259))
    else
      (if x < 14 then
        (if x < 13 then 3851293674005064445116433017 else 15887555131978625363323785322)
      else (if x < 15 then 5552388692162520149567224374 else 15226157008922512526465941841))))

private def orderVP12 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 24899925325682504906630038341 else 34573693642442497286794134841)
      else (if x < 3 then 44247461959202489666958231341 else 53921230275962482047122327841))
    else
      (if x < 6 then
        (if x < 5 then 4617919448514334461783313173 else 36048121014941267547085521534)
      else (if x < 7 then 7026816064661290459022035159 else 38466563093251656339905745659)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 9445258143851288554063059284 else 40885005172441654434933969784)
      else (if x < 11 then 11863700223041286649104083409 else 52343406923334292063616988149))
    else
      (if x < 14 then
        (if x < 13 then 50085325887398202552343918843 else 52370828746206987079647111541)
      else
        (if x < 15 then 45528118475946652196779483253 else 21340311457194351146775208409))))

private def orderVP13 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 54279338872979629487151786284 else 23156051635496284367914676873)
      else (if x < 3 then 2089347223772491244367312670 else 11982377720826207366104278310))
    else
      (if x < 6 then
        (if x < 5 then 4527902110922906629938910460 else 28999549234113399645976594050)
      else (if x < 7 then 12852738230327170196815704470 else 40700473439248786015880004830)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 25961441242087697146163411832 else 186398812917781744859613103)
      else (if x < 11 then 51328517398714367062002551427 else 30877560219208338403499221665))
    else
      (if x < 14 then
        (if x < 13 then 54208844726391385631129274209 else 18536007100092139136496849268)
      else
        (if x < 15 then 54802762628122327109396463959 else 25611370148530903512895609002))))

private def orderVP14 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 49730984682596192839212773982 else 43736468914962533859714873785)
      else (if x < 3 then 43899275257841819602571795188 else 10970796341932643909841337073))
    else
      (if x < 6 then
        (if x < 5 then 38827553102743242395771573416 else 48330522858370387968227310152)
      else (if x < 7 then 12656583087788829929898439359 else 24220162945110202992844376877)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 15662727652646839085709420373 else 9542186450614313744502296942)
      else (if x < 11 then 35097681550809133210066024958 else 18602821544382575791406596242))
    else
      (if x < 14 then
        (if x < 13 then 50798200948322701733853926380 else 2728902547190081344371861925)
      else
        (if x < 15 then 55116747195419267551707830058 else 17738741764433709822161037520))))

private def orderVP15 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 54605957993290433105771329030 else 6799376971472236159329584607)
      else (if x < 3 then 9133463398358916330080407621 else 47437206904659598496538272841))
    else
      (if x < 6 then
        (if x < 5 then 34496585540560986105935219717 else 57145136473897559027414309834)
      else (if x < 7 then 35330527137003678972807993457 else 9019211839382202474519187625)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 27547691110904208561206044158 else 45248442449972118326131503685)
      else (if x < 11 then 58368565102598182346490616556 else 13121824834171610066665988653))
    else
      (if x < 14 then
        (if x < 13 then 49387034363602786830469595534 else 13177631605119167624967276769)
      else
        (if x < 15 then 14933348969871357756710685523 else 58185157822455512958924383605))))

private def orderVP16 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 7767297030970547429850928772 else 3217751249825486082853832275)
      else (if x < 3 then 12073407600338973938062866243 else 7487378473852735854269744510))
    else
      (if x < 6 then
        (if x < 5 then 17161146790612728234433839591 else 26834915107372720614597936091)
      else (if x < 7 then 36508683424132712994762032591 else 46182451740892705374926129091)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 55856220057652697755090225591 else 56351933315205157214620502955)
      else (if x < 11 then 27345389363220032197710750659 else 58770375394551123147176864284))
    else
      (if x < 14 then
        (if x < 13 then 29763831442410030292751774784 else 742526493009662506909088409)
      else
        (if x < 15 then 32167516126341060746499998909 else 12116691043904833528173464342))))

private def orderVP17 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 20971534190898753077792213913 else 16425420733565245343359875540)
      else (if x < 3 then 24026690853196866581318388420 else 38272944182758842555994720075))
    else
      (if x < 6 then
        (if x < 5 then 28556951202965888001341027152 else 11648772207676496911773561401)
      else (if x < 7 then 40085142983922039343105164491 else 40006761141247028502501235337)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 30551130922503275152711358899 else 57087652852830509774502365172)
      else (if x < 11 then 15177749176774707834636960413 else 49316619861162088648346561305))
    else
      (if x < 14 then
        (if x < 13 then 27491148129656222950940759097 else 59819630350112181210113108134)
      else
        (if x < 15 then 44455730936545700591286194408 else 20276126106849286815376634259))))

private def orderVP18 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 17402628860777791309326006502 else 24123428207701597733972559005)
      else (if x < 3 then 21151534845360725117544175440 else 29521068524472427680770453712))
    else
      (if x < 6 then
        (if x < 5 then 21463337254537955040107784263 else 36870302130621803968392198637)
      else (if x < 7 then 4760155930626593655623358165 else 49538806065025716752427831585)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 32733079063791408581484446800 else 17112068815475477885501303053)
      else (if x < 11 then 6358012600585832431573057977 else 11537309138710166684020417510))
    else
      (if x < 14 then
        (if x < 13 then 55659909973905384464363357674 else 48231358309249950395239878828)
      else
        (if x < 15 then 24054609813290931554248730384 else 40742560374434033519098597934))))

private def orderVP19 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 40901150673891676446924858918 else 34897240809480097553057236515)
      else (if x < 3 then 12463344012851369337906665310 else 7874325281919075427209165803))
    else
      (if x < 6 then
        (if x < 5 then 39504716884916428458812740616 else 58095668972020234339142085227)
      else (if x < 7 then 53761239673511809054746771529 else 26058178925338326724851268022)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 24017783743492253988973336500 else 19984165781643679527652132500)
      else (if x < 11 then 27835659912360991447403378533 else 84075836982249067262462175))
    else
      (if x < 14 then
        (if x < 13 then 16338483315586687836023067210 else 19664927843191715598917720892)
      else
        (if x < 15 then 59945570080346399440577247893 else 13192071053411565073820320375))))

private def orderVP20 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 14962282904167479122805179675 else 30353257744275001829220053295)
      else (if x < 3 then 10198500440951567086633685593 else 43954650310626017392699839616))
    else
      (if x < 6 then
        (if x < 5 then 43687491855666739175197104977 else 37809407198201164239155491359)
      else (if x < 7 then 32297838557654859044102428410 else 46609381557234974134269048860)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 40260255417874701615279457597 else 37993115491448212105535690378)
      else (if x < 11 then 57207712904586983234615850756 else 35759140754425680058372182508))
    else
      (if x < 14 then
        (if x < 13 then 11580478005274568371638216884 else 477870542846151383054967762)
      else
        (if x < 15 then 20737609844607048352827574405 else 45611856312537577601887184545))))

private def orderVP21 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 60340593691175785749886678560 else 52896740090963342531348189835)
      else (if x < 3 then 16910676735787435962293285905 else 760527834377179703696894810))
    else
      (if x < 6 then
        (if x < 5 then 28608263043298795540674884205 else 33216767479376147718330579207)
      else (if x < 7 then 48544612477424428224364509478 else 39620117361536701898061051922)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 18785349823258347917472881120 else 56627286805581383718314333424)
      else (if x < 11 then 11472928113879777884553773303 else 47741407605398003607305138259))
    else
      (if x < 14 then
        (if x < 13 then 13533917148144362259269650342 else 36067421007159759796079655970)
      else
        (if x < 15 then 31659015914271511025815353242 else 42097445042211078609448044675))))

private def orderVP22 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 6132140863670428482873271916 else 43664437261123204217724597166)
      else (if x < 3 then 38658525429147024819187182402 else 564372692859194843593159234))
    else
      (if x < 6 then
        (if x < 5 then 26638605024520372453016561852 else 55450303787842774738011437010)
      else (if x < 7 then 8387803895070266761474953400 else 51181255181246125285447381735)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 6509581923876207737850332325 else 38705990552856167208589480315)
      else (if x < 11 then 51097740527922147219210286900 else 43024536799469277064459609273))
    else
      (if x < 14 then
        (if x < 13 then 12901858182655237791986828895 else 20764300770516942113224512780)
      else (if x < 15 then 49695244789801780310644437120 else 6712663163085270451142298403))))

private def orderVP23 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then
        (if x < 1 then 37763438587899631892470944716 else 2779166948227248028634278417)
      else (if x < 3 then 45053077156363686918627988364 else 51633569995041800501927134720))
    else
      (if x < 6 then
        (if x < 5 then 57375501952439072081027712177 else 15455480714755263843803521933)
      else (if x < 7 then 33156232053468320336690031625 else 53531680944218186150115575931)))
  else
    (if x < 12 then
      (if x < 10 then
        (if x < 9 then 34299252994086600407617007798 else 10121856971817227447340692009)
      else (if x < 11 then 1095660403143345362932087164 else 12514907178982121741623580898))
    else
      (if x < 14 then
        (if x < 13 then 37103686172685456033661228280 else 56126528062296321593364887637)
      else
        (if x < 15 then 51571392761687496301972669410 else 60427488185120442198179345618))))

private def orderVP24 (x : ℕ) : ℕ :=
  (if x < 2 then
    (if x < 1 then 15709609162271905281529340685 else 35057145795791890041857532841)
  else (if x < 3 then 54404682429311874802185725841 else 36739682888569))

private def orderV (n : ℕ) : ℕ :=
  let j := n / 8 % 16;
  let s := n / 128;
  let v :=
    (if s < 12 then
      (if s < 6 then
        (if s < 3 then
          (if s < 1 then orderVP0 j else (if s < 2 then orderVP1 j else orderVP2 j))
        else (if s < 4 then orderVP3 j else (if s < 5 then orderVP4 j else orderVP5 j)))
      else
        (if s < 9 then
          (if s < 7 then orderVP6 j else (if s < 8 then orderVP7 j else orderVP8 j))
        else (if s < 10 then orderVP9 j else (if s < 11 then orderVP10 j else orderVP11 j))))
    else
      (if s < 18 then
        (if s < 15 then
          (if s < 13 then orderVP12 j else (if s < 14 then orderVP13 j else orderVP14 j))
        else (if s < 16 then orderVP15 j else (if s < 17 then orderVP16 j else orderVP17 j)))
      else
        (if s < 21 then
          (if s < 19 then orderVP18 j else (if s < 20 then orderVP19 j else orderVP20 j))
        else
          (if s < 23 then (if s < 22 then orderVP21 j else orderVP22 j)
          else (if s < 24 then orderVP23 j else orderVP24 j)))));
  (v >>> (12 * (n % 8))) % 4096

private def valP (i : Fin 3) (b : ℕ) : ℕ × ℕ :=
  (xx (off i + b), yy (off i + b))

private def codeP (i : Fin 3) (v : ℕ × ℕ) : ℕ :=
  (![lookup0, lookup1, lookup2] i) (v.1 * modu i + v.2)

private def atRank (i : Fin 3) (j : ℕ) : ℕ :=
  orderV (![0, 100, 600] i + j)

private def limit (i : Fin 3) : ℕ :=
  ![100, 500, 2500] i

private def rowCheck (i : Fin 3) (b : ℕ) : Prop :=
  b % 5 ≠ 0 →
    let loc := codeP i (valP i b);
    let r := rankV (off i + b);
    sig i b = valP i b ∧
      loc % 64 = sz (off i + b) ∧
        loc / 64 ≤ r ∧
          r < loc / 64 + loc % 64 ∧
            loc / 64 + loc % 64 ≤ limit i ∧
              atRank i r = b ∧
                (sig i b = cuspV i ↔ (2 * b + 1) % (![25, 25, 125] i) = 0) ∧
                  (1 < sz (off i + b) → b % 5 = 2) ∧
                    (sz (off i + b) ≤ peak i) ∧
                      (sz (off i + b) = peak i ↔ valP i b ∈ pmax i) ∧
                        sz (off i + b) ∈ List.ofFn (width i)

private def rankCheck (i : Fin 3) (j : ℕ) : Prop :=
  let b := atRank i j;
  let v := valP i b;
  let loc := codeP i v;
  b < modu i ∧
    b % 5 ≠ 0 ∧
      rankV (off i + b) = j ∧
        valP i (atRank i (loc / 64)) = v ∧
          (j + 1 < loc / 64 + loc % 64 → valP i (atRank i (j + 1)) = v)

private def rr0 (j : ℕ) : Prop :=
  rowCheck 0 j

private theorem rrall0C0 : ∀ t : Fin 50, rr0 (0 + t.val) := by
  unfold rr0 rowCheck
  decide +kernel

private theorem rrall0C1 : ∀ t : Fin 50, rr0 (50 + t.val) := by
  unfold rr0 rowCheck
  decide +kernel

private theorem rrall0C2 : ∀ t : Fin 25, rr0 (100 + t.val) := by
  unfold rr0 rowCheck
  decide +kernel

private theorem rrall0 (n : ℕ) (hn : n ≤ 124) : rr0 n := by
  by_cases high : 100 ≤ n
  · let t : Fin 25 := ⟨n - 100, by omega⟩; have e : 100 + t.val = n := by dsimp [t]; omega
    exact e ▸ rrall0C2 t
  let b : Fin 2 := ⟨n / 50, by omega⟩; let t : Fin 50 := Fin.ofNat 50 n;
  have h : ∀ b : Fin 2, rr0 (50 * b.val + t.val) := by
    intro b; fin_cases b
    · exact rrall0C0 t
    · exact rrall0C1 t
  have e : 50 * b.val + t.val = n := by change 50 * (n / 50) + n % 50 = n; omega
  exact e ▸ h b

private def ii0 (j : ℕ) : Prop :=
  rankCheck 0 j

private theorem iiall0C0 : ∀ t : Fin 50, ii0 (0 + t.val) := by
  unfold ii0 rankCheck
  decide +kernel

private theorem iiall0C1 : ∀ t : Fin 50, ii0 (50 + t.val) := by
  unfold ii0 rankCheck
  decide +kernel

private theorem iiall0 (n : ℕ) (hn : n ≤ 99) : ii0 n := by
  let b : Fin 2 := ⟨n / 50, by omega⟩; let t : Fin 50 := Fin.ofNat 50 n;
  have h : ∀ b : Fin 2, ii0 (50 * b.val + t.val) := by
    intro b; fin_cases b
    · exact iiall0C0 t
    · exact iiall0C1 t
  have e : 50 * b.val + t.val = n := by change 50 * (n / 50) + n % 50 = n; omega
  exact e ▸ h b

private def rr1 (j : ℕ) : Prop :=
  rowCheck 1 j

private theorem rrall1C0 : ∀ t : Fin 50, rr1 (0 + t.val) := by
  unfold rr1 rowCheck
  decide +kernel

private theorem rrall1C1 : ∀ t : Fin 50, rr1 (50 + t.val) := by
  unfold rr1 rowCheck
  decide +kernel

private theorem rrall1C2 : ∀ t : Fin 50, rr1 (100 + t.val) := by
  unfold rr1 rowCheck
  decide +kernel

private theorem rrall1C3 : ∀ t : Fin 50, rr1 (150 + t.val) := by
  unfold rr1 rowCheck
  decide +kernel

private theorem rrall1C4 : ∀ t : Fin 50, rr1 (200 + t.val) := by
  unfold rr1 rowCheck
  decide +kernel

private theorem rrall1C5 : ∀ t : Fin 50, rr1 (250 + t.val) := by
  unfold rr1 rowCheck
  decide +kernel

private theorem rrall1C6 : ∀ t : Fin 50, rr1 (300 + t.val) := by
  unfold rr1 rowCheck
  decide +kernel

private theorem rrall1C7 : ∀ t : Fin 50, rr1 (350 + t.val) := by
  unfold rr1 rowCheck
  decide +kernel

private theorem rrall1C8 : ∀ t : Fin 50, rr1 (400 + t.val) := by
  unfold rr1 rowCheck
  decide +kernel

private theorem rrall1C9 : ∀ t : Fin 50, rr1 (450 + t.val) := by
  unfold rr1 rowCheck
  decide +kernel

private theorem rrall1C10 : ∀ t : Fin 50, rr1 (500 + t.val) := by
  unfold rr1 rowCheck
  decide +kernel

private theorem rrall1C11 : ∀ t : Fin 50, rr1 (550 + t.val) := by
  unfold rr1 rowCheck
  decide +kernel

private theorem rrall1C12 : ∀ t : Fin 25, rr1 (600 + t.val) := by
  unfold rr1 rowCheck
  decide +kernel

private theorem rrall1 (n : ℕ) (hn : n ≤ 624) : rr1 n := by
  by_cases high : 600 ≤ n
  · let t : Fin 25 := ⟨n - 600, by omega⟩; have e : 600 + t.val = n := by dsimp [t]; omega
    exact e ▸ rrall1C12 t
  let b : Fin 12 := ⟨n / 50, by omega⟩; let t : Fin 50 := Fin.ofNat 50 n;
  have h : ∀ b : Fin 12, rr1 (50 * b.val + t.val) := by
    intro b; fin_cases b
    · exact rrall1C0 t
    · exact rrall1C1 t
    · exact rrall1C2 t
    · exact rrall1C3 t
    · exact rrall1C4 t
    · exact rrall1C5 t
    · exact rrall1C6 t
    · exact rrall1C7 t
    · exact rrall1C8 t
    · exact rrall1C9 t
    · exact rrall1C10 t
    · exact rrall1C11 t
  have e : 50 * b.val + t.val = n := by change 50 * (n / 50) + n % 50 = n; omega
  exact e ▸ h b

private def ii1 (j : ℕ) : Prop :=
  rankCheck 1 j

private theorem iiall1C0 : ∀ t : Fin 50, ii1 (0 + t.val) := by
  unfold ii1 rankCheck
  decide +kernel

private theorem iiall1C1 : ∀ t : Fin 50, ii1 (50 + t.val) := by
  unfold ii1 rankCheck
  decide +kernel

private theorem iiall1C2 : ∀ t : Fin 50, ii1 (100 + t.val) := by
  unfold ii1 rankCheck
  decide +kernel

private theorem iiall1C3 : ∀ t : Fin 50, ii1 (150 + t.val) := by
  unfold ii1 rankCheck
  decide +kernel

private theorem iiall1C4 : ∀ t : Fin 50, ii1 (200 + t.val) := by
  unfold ii1 rankCheck
  decide +kernel

private theorem iiall1C5 : ∀ t : Fin 50, ii1 (250 + t.val) := by
  unfold ii1 rankCheck
  decide +kernel

private theorem iiall1C6 : ∀ t : Fin 50, ii1 (300 + t.val) := by
  unfold ii1 rankCheck
  decide +kernel

private theorem iiall1C7 : ∀ t : Fin 50, ii1 (350 + t.val) := by
  unfold ii1 rankCheck
  decide +kernel

private theorem iiall1C8 : ∀ t : Fin 50, ii1 (400 + t.val) := by
  unfold ii1 rankCheck
  decide +kernel

private theorem iiall1C9 : ∀ t : Fin 50, ii1 (450 + t.val) := by
  unfold ii1 rankCheck
  decide +kernel

private theorem iiall1 (n : ℕ) (hn : n ≤ 499) : ii1 n := by
  let b : Fin 10 := ⟨n / 50, by omega⟩; let t : Fin 50 := Fin.ofNat 50 n;
  have h : ∀ b : Fin 10, ii1 (50 * b.val + t.val) := by
    intro b; fin_cases b
    · exact iiall1C0 t
    · exact iiall1C1 t
    · exact iiall1C2 t
    · exact iiall1C3 t
    · exact iiall1C4 t
    · exact iiall1C5 t
    · exact iiall1C6 t
    · exact iiall1C7 t
    · exact iiall1C8 t
    · exact iiall1C9 t
  have e : 50 * b.val + t.val = n := by change 50 * (n / 50) + n % 50 = n; omega
  exact e ▸ h b

private def rr2 (j : ℕ) : Prop :=
  rowCheck 2 j

private theorem rrall2C0 : ∀ t : Fin 50, rr2 (0 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C1 : ∀ t : Fin 50, rr2 (50 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C2 : ∀ t : Fin 50, rr2 (100 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C3 : ∀ t : Fin 50, rr2 (150 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C4 : ∀ t : Fin 50, rr2 (200 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C5 : ∀ t : Fin 50, rr2 (250 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C6 : ∀ t : Fin 50, rr2 (300 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C7 : ∀ t : Fin 50, rr2 (350 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C8 : ∀ t : Fin 50, rr2 (400 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C9 : ∀ t : Fin 50, rr2 (450 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C10 : ∀ t : Fin 50, rr2 (500 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C11 : ∀ t : Fin 50, rr2 (550 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C12 : ∀ t : Fin 50, rr2 (600 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C13 : ∀ t : Fin 50, rr2 (650 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C14 : ∀ t : Fin 50, rr2 (700 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C15 : ∀ t : Fin 50, rr2 (750 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C16 : ∀ t : Fin 50, rr2 (800 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C17 : ∀ t : Fin 50, rr2 (850 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C18 : ∀ t : Fin 50, rr2 (900 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C19 : ∀ t : Fin 50, rr2 (950 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C20 : ∀ t : Fin 50, rr2 (1000 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C21 : ∀ t : Fin 50, rr2 (1050 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C22 : ∀ t : Fin 50, rr2 (1100 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C23 : ∀ t : Fin 50, rr2 (1150 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C24 : ∀ t : Fin 50, rr2 (1200 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C25 : ∀ t : Fin 50, rr2 (1250 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C26 : ∀ t : Fin 50, rr2 (1300 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C27 : ∀ t : Fin 50, rr2 (1350 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C28 : ∀ t : Fin 50, rr2 (1400 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C29 : ∀ t : Fin 50, rr2 (1450 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C30 : ∀ t : Fin 50, rr2 (1500 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C31 : ∀ t : Fin 50, rr2 (1550 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C32 : ∀ t : Fin 50, rr2 (1600 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C33 : ∀ t : Fin 50, rr2 (1650 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C34 : ∀ t : Fin 50, rr2 (1700 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C35 : ∀ t : Fin 50, rr2 (1750 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C36 : ∀ t : Fin 50, rr2 (1800 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C37 : ∀ t : Fin 50, rr2 (1850 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C38 : ∀ t : Fin 50, rr2 (1900 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C39 : ∀ t : Fin 50, rr2 (1950 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C40 : ∀ t : Fin 50, rr2 (2000 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C41 : ∀ t : Fin 50, rr2 (2050 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C42 : ∀ t : Fin 50, rr2 (2100 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C43 : ∀ t : Fin 50, rr2 (2150 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C44 : ∀ t : Fin 50, rr2 (2200 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C45 : ∀ t : Fin 50, rr2 (2250 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C46 : ∀ t : Fin 50, rr2 (2300 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C47 : ∀ t : Fin 50, rr2 (2350 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C48 : ∀ t : Fin 50, rr2 (2400 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C49 : ∀ t : Fin 50, rr2 (2450 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C50 : ∀ t : Fin 50, rr2 (2500 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C51 : ∀ t : Fin 50, rr2 (2550 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C52 : ∀ t : Fin 50, rr2 (2600 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C53 : ∀ t : Fin 50, rr2 (2650 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C54 : ∀ t : Fin 50, rr2 (2700 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C55 : ∀ t : Fin 50, rr2 (2750 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C56 : ∀ t : Fin 50, rr2 (2800 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C57 : ∀ t : Fin 50, rr2 (2850 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C58 : ∀ t : Fin 50, rr2 (2900 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C59 : ∀ t : Fin 50, rr2 (2950 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C60 : ∀ t : Fin 50, rr2 (3000 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C61 : ∀ t : Fin 50, rr2 (3050 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2C62 : ∀ t : Fin 25, rr2 (3100 + t.val) := by
  unfold rr2 rowCheck
  decide +kernel

private theorem rrall2 (n : ℕ) (hn : n ≤ 3124) : rr2 n := by
  by_cases high : 3100 ≤ n
  · let t : Fin 25 := ⟨n - 3100, by omega⟩; have e : 3100 + t.val = n := by dsimp [t]; omega
    exact e ▸ rrall2C62 t
  let b : Fin 62 := ⟨n / 50, by omega⟩; let t : Fin 50 := Fin.ofNat 50 n;
  have h : ∀ b : Fin 62, rr2 (50 * b.val + t.val) := by
    intro b; fin_cases b
    · exact rrall2C0 t
    · exact rrall2C1 t
    · exact rrall2C2 t
    · exact rrall2C3 t
    · exact rrall2C4 t
    · exact rrall2C5 t
    · exact rrall2C6 t
    · exact rrall2C7 t
    · exact rrall2C8 t
    · exact rrall2C9 t
    · exact rrall2C10 t
    · exact rrall2C11 t
    · exact rrall2C12 t
    · exact rrall2C13 t
    · exact rrall2C14 t
    · exact rrall2C15 t
    · exact rrall2C16 t
    · exact rrall2C17 t
    · exact rrall2C18 t
    · exact rrall2C19 t
    · exact rrall2C20 t
    · exact rrall2C21 t
    · exact rrall2C22 t
    · exact rrall2C23 t
    · exact rrall2C24 t
    · exact rrall2C25 t
    · exact rrall2C26 t
    · exact rrall2C27 t
    · exact rrall2C28 t
    · exact rrall2C29 t
    · exact rrall2C30 t
    · exact rrall2C31 t
    · exact rrall2C32 t
    · exact rrall2C33 t
    · exact rrall2C34 t
    · exact rrall2C35 t
    · exact rrall2C36 t
    · exact rrall2C37 t
    · exact rrall2C38 t
    · exact rrall2C39 t
    · exact rrall2C40 t
    · exact rrall2C41 t
    · exact rrall2C42 t
    · exact rrall2C43 t
    · exact rrall2C44 t
    · exact rrall2C45 t
    · exact rrall2C46 t
    · exact rrall2C47 t
    · exact rrall2C48 t
    · exact rrall2C49 t
    · exact rrall2C50 t
    · exact rrall2C51 t
    · exact rrall2C52 t
    · exact rrall2C53 t
    · exact rrall2C54 t
    · exact rrall2C55 t
    · exact rrall2C56 t
    · exact rrall2C57 t
    · exact rrall2C58 t
    · exact rrall2C59 t
    · exact rrall2C60 t
    · exact rrall2C61 t
  have e : 50 * b.val + t.val = n := by change 50 * (n / 50) + n % 50 = n; omega
  exact e ▸ h b

private def ii2 (j : ℕ) : Prop :=
  rankCheck 2 j

private theorem iiall2C0 : ∀ t : Fin 50, ii2 (0 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C1 : ∀ t : Fin 50, ii2 (50 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C2 : ∀ t : Fin 50, ii2 (100 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C3 : ∀ t : Fin 50, ii2 (150 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C4 : ∀ t : Fin 50, ii2 (200 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C5 : ∀ t : Fin 50, ii2 (250 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C6 : ∀ t : Fin 50, ii2 (300 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C7 : ∀ t : Fin 50, ii2 (350 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C8 : ∀ t : Fin 50, ii2 (400 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C9 : ∀ t : Fin 50, ii2 (450 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C10 : ∀ t : Fin 50, ii2 (500 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C11 : ∀ t : Fin 50, ii2 (550 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C12 : ∀ t : Fin 50, ii2 (600 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C13 : ∀ t : Fin 50, ii2 (650 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C14 : ∀ t : Fin 50, ii2 (700 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C15 : ∀ t : Fin 50, ii2 (750 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C16 : ∀ t : Fin 50, ii2 (800 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C17 : ∀ t : Fin 50, ii2 (850 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C18 : ∀ t : Fin 50, ii2 (900 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C19 : ∀ t : Fin 50, ii2 (950 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C20 : ∀ t : Fin 50, ii2 (1000 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C21 : ∀ t : Fin 50, ii2 (1050 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C22 : ∀ t : Fin 50, ii2 (1100 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C23 : ∀ t : Fin 50, ii2 (1150 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C24 : ∀ t : Fin 50, ii2 (1200 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C25 : ∀ t : Fin 50, ii2 (1250 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C26 : ∀ t : Fin 50, ii2 (1300 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C27 : ∀ t : Fin 50, ii2 (1350 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C28 : ∀ t : Fin 50, ii2 (1400 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C29 : ∀ t : Fin 50, ii2 (1450 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C30 : ∀ t : Fin 50, ii2 (1500 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C31 : ∀ t : Fin 50, ii2 (1550 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C32 : ∀ t : Fin 50, ii2 (1600 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C33 : ∀ t : Fin 50, ii2 (1650 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C34 : ∀ t : Fin 50, ii2 (1700 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C35 : ∀ t : Fin 50, ii2 (1750 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C36 : ∀ t : Fin 50, ii2 (1800 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C37 : ∀ t : Fin 50, ii2 (1850 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C38 : ∀ t : Fin 50, ii2 (1900 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C39 : ∀ t : Fin 50, ii2 (1950 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C40 : ∀ t : Fin 50, ii2 (2000 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C41 : ∀ t : Fin 50, ii2 (2050 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C42 : ∀ t : Fin 50, ii2 (2100 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C43 : ∀ t : Fin 50, ii2 (2150 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C44 : ∀ t : Fin 50, ii2 (2200 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C45 : ∀ t : Fin 50, ii2 (2250 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C46 : ∀ t : Fin 50, ii2 (2300 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C47 : ∀ t : Fin 50, ii2 (2350 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C48 : ∀ t : Fin 50, ii2 (2400 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2C49 : ∀ t : Fin 50, ii2 (2450 + t.val) := by
  unfold ii2 rankCheck
  decide +kernel

private theorem iiall2 (n : ℕ) (hn : n ≤ 2499) : ii2 n := by
  let b : Fin 50 := ⟨n / 50, by omega⟩; let t : Fin 50 := Fin.ofNat 50 n;
  have h : ∀ b : Fin 50, ii2 (50 * b.val + t.val) := by
    intro b; fin_cases b
    · exact iiall2C0 t
    · exact iiall2C1 t
    · exact iiall2C2 t
    · exact iiall2C3 t
    · exact iiall2C4 t
    · exact iiall2C5 t
    · exact iiall2C6 t
    · exact iiall2C7 t
    · exact iiall2C8 t
    · exact iiall2C9 t
    · exact iiall2C10 t
    · exact iiall2C11 t
    · exact iiall2C12 t
    · exact iiall2C13 t
    · exact iiall2C14 t
    · exact iiall2C15 t
    · exact iiall2C16 t
    · exact iiall2C17 t
    · exact iiall2C18 t
    · exact iiall2C19 t
    · exact iiall2C20 t
    · exact iiall2C21 t
    · exact iiall2C22 t
    · exact iiall2C23 t
    · exact iiall2C24 t
    · exact iiall2C25 t
    · exact iiall2C26 t
    · exact iiall2C27 t
    · exact iiall2C28 t
    · exact iiall2C29 t
    · exact iiall2C30 t
    · exact iiall2C31 t
    · exact iiall2C32 t
    · exact iiall2C33 t
    · exact iiall2C34 t
    · exact iiall2C35 t
    · exact iiall2C36 t
    · exact iiall2C37 t
    · exact iiall2C38 t
    · exact iiall2C39 t
    · exact iiall2C40 t
    · exact iiall2C41 t
    · exact iiall2C42 t
    · exact iiall2C43 t
    · exact iiall2C44 t
    · exact iiall2C45 t
    · exact iiall2C46 t
    · exact iiall2C47 t
    · exact iiall2C48 t
    · exact iiall2C49 t
  have e : 50 * b.val + t.val = n := by change 50 * (n / 50) + n % 50 = n; omega
  exact e ▸ h b

private theorem rrC (i : Fin 3) (n : ℕ) (h : n < modu i) : rowCheck i n := by
  fin_cases i
  · exact rrall0 n (by change n < 125 at h; omega)
  · exact rrall1 n (by change n < 625 at h; omega)
  · exact rrall2 n (by change n < 3125 at h; omega)

private theorem iiC (i : Fin 3) (n : ℕ) (h : n < limit i) : rankCheck i n := by
  fin_cases i
  · exact iiall0 n (by change n < 100 at h; omega)
  · exact iiall1 n (by change n < 500 at h; omega)
  · exact iiall2 n (by change n < 2500 at h; omega)

private theorem ok (i : Fin 3) (b : ℕ) (h : b ∈ domainC i) : rowCheck i b :=
  rrC i b (Finset.mem_range.mp (Finset.mem_filter.mp h).1)

private theorem sizeC (i : Fin 3) (b : ℕ) (h : b ∈ domainC i) :
    (fiber i (sig i b)).card = sz (off i + b) := by
  let v := valP i b; let loc := codeP i v; let start := loc / 64; let len := loc % 64;
  let rank := rankV (off i + b)
  have t := ok i b h (Finset.mem_filter.mp h).2
  have ht : sig i b = v := t.1; have sz0 : len = sz (off i + b) := t.2.1
  have hr : start ≤ rank := t.2.2.1; have hi : rank < start + len := t.2.2.2.1;
  have bound : start + len ≤ limit i := t.2.2.2.2.1
  have o : atRank i rank = b := t.2.2.2.2.2.1
  have f0 := iiC i rank (by
  omega); unfold rankCheck at f0; rw [o] at f0
  have zero : valP i (atRank i start) = v := f0.2.2.2.1
  have hot (j : ℕ) (hj : j < len) : valP i (atRank i (start + j)) = v := by
    induction j with
    | zero => simpa only [Nat.add_zero] using zero
    | succ j ih =>
      have prev := ih (by omega)
      have ss := iiC i (start + j) (by omega)
      have next := ss.2.2.2.2
      rw [prev] at next
      apply next
      change start + j + 1 < start + len
      omega
  rw [← sz0, ← Finset.card_range len]; symm;
  apply Finset.card_bij (fun j _ ↦ atRank i (start + j))
  · intro j hj; have h1 := Finset.mem_range.mp hj; have t := iiC i (start + j) (by
    omega)
    have dom : atRank i (start + j) ∈ domainC i :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t.1, t.2.1⟩
    exact Finset.mem_filter.mpr ⟨dom, ((ok i _ dom t.2.1).1).trans ((hot j h1).trans ht.symm)⟩
  · intro j hj k hk eq; have jj := Finset.mem_range.mp hj; have kk := Finset.mem_range.mp hk;
    have a := (iiC i (start + j) (by
    omega)).2.2.1
    have b := (iiC i (start + k) (by omega)).2.2.1; rw [eq] at a; omega
  · intro c hc; obtain ⟨hm, he⟩ := Finset.mem_filter.mp hc;
    have w := ok i c hm (Finset.mem_filter.mp hm).2;
    have same : valP i c = v := w.1.symm.trans (he.trans ht); let q := rankV (off i + c)
    have u0 := w.2.2.1; have u1 := w.2.2.2.1; rw [same] at u0 u1; change start ≤ q at u0;
    change q < start + len at u1
    refine ⟨q - start, Finset.mem_range.mpr (by
    omega), ?_⟩
    have z : start + (q - start) = q := by omega
    rw [z]; exact w.2.2.2.2.2.1

private theorem totalW (i : Fin 3) (w : ℕ) :
    numS i w * w = ∑ b ∈ domainC i, if sz (off i + b) = w then 1 else 0 := by
  let dom := domainC i; let im := dom.image (sig i);
  have step :=
    Finset.sum_fiberwise_of_maps_to (s := dom) (t := im) (g := sig i)
      (fun b hb ↦ Finset.mem_image_of_mem _ hb)
      (fun b ↦ if (fiber i (sig i b)).card = w then 1 else 0)
  have point (v : ℕ × ℕ) :
    (∑ b ∈ dom.filter (fun b ↦ sig i b = v), if (fiber i (sig i b)).card = w then 1 else 0) =
      (if (fiber i v).card = w then w else 0) := by
    calc
      _ = ∑ b ∈ dom.filter (fun b ↦ sig i b = v), if (fiber i v).card = w then 1 else 0 := by
        apply Finset.sum_congr rfl; intro b hb; rw [(Finset.mem_filter.mp hb).2]
      _ = _ := by
        rw [Finset.sum_ite_irrel]
        change (if _ then ∑ _b ∈ fiber i v, (1 : ℕ) else _) = _;
        by_cases h : (fiber i v).card = w <;> simp [h]
  calc
    _ = ∑ v ∈ im, if (fiber i v).card = w then w else 0 := by
      unfold numS
      rw [Finset.card_filter, Finset.sum_mul]; apply Finset.sum_congr rfl; intro v _;
      split <;> simp_all
    _ = _ := by
      simp_rw [← point]; rw [step]; apply Finset.sum_congr rfl; intro b hb
      rw [sizeC i b hb]

private theorem nums :
    ∀ i : Fin 3,
      ∀ j : Fin 4,
        0 < width i j →
          (∑ b ∈ domainC i, if sz (off i + b) = width i j then 1 else 0) =
            mass i j * width i j :=
  by decide +kernel

private theorem allC :
    (∀ i : Fin 3,
        ∀ b c : ℕ,
          unitC i b →
            unitC i c →
              let z : ZMod (modu i) := b;
              let w : ZMod (modu i) := c;
              (sig i b = sig i c ↔
                (z - w) * (4 * z * w - 1) = 0 ∧
                  (z - w) * (4 * z * w * (z + w - 1) + 2) = 0)) ∧
      (∀ i : Fin 3, ∀ j : Fin 4, 0 < width i j → numS i (width i j) = mass i j) ∧
        ∀ i : Fin 3,
          ∀ b ∈ domainC i,
            (sig i b = cuspV i ↔ (2 * b + 1) % (![25, 25, 125] i) = 0) ∧
              (1 < (fiber i (sig i b)).card → b % 5 = 2) ∧
                (fiber i (sig i b)).card ≤ peak i ∧
                  ((fiber i (sig i b)).card = peak i ↔ sig i b ∈ pmax i) ∧
                    (fiber i (sig i b)).card ∈ List.ofFn (width i) := by
  refine ⟨exactP, ?_, ?_⟩
  · intro i j hw; have e := (totalW i (width i j)).trans (nums i j hw);
    exact Nat.eq_of_mul_eq_mul_right hw e
  · intro i b h; rw [sizeC i b h]; have a := ok i b h (Finset.mem_filter.mp h).2;
    have z := a.2.2.2.2.2.2; refine ⟨z.1, z.2.1, z.2.2.1, ?_, z.2.2.2.2⟩; rw [a.1];
    exact z.2.2.2.1

/-- **Determine quadratic multiplier fibers at three five-power precisions**

For the family $bz+1/z$ let $a=2b-1$ and $t=1/b$, the two repeated and remaining fixed-point
multipliers. Take $S(b)=(2a+t,a^2+2at)$ for units $b$ modulo $5^e$, where $e=3,4,5$. Two units
$b,c$ have the same coordinates precisely when both $(b-c)(4bc-1)$ and $(b-c)(4bc(b+c-1)+2)$
vanish modulo $5^e$.

Modulo 125, fiber sizes $1,5,10$ occur $75,1,2$ times. Modulo 625, sizes $1,5,25$ occur
$375,20,1$ times. Modulo 3125, sizes $1,5,25,50$ occur $1875,100,1,2$ times. Every multiple
fiber consists of parameters congruent to two modulo five. The special value $(-6,12)$ occurs
exactly when $5^{\lceil e/2\rceil}$ divides $2b+1$. The largest fibers have coordinates
$(69,12),(44,12)$ at the first precision, $(-6,12)$ at the second, and $(1869,12),(1244,12)$
at the third.

Source: Joseph H. Silverman, [*Moduli Spaces for Dynamical Systems*](https://www.math.brown.edu/johsilve/Presentations/2016CalgaryCNTAPlenaryTalk.pdf#page=13)
CNTA Calgary, 21 June 2016, printed slides 12 and 17–18 (PDF pp. 13 and 18–19), for symmetric
multipliers and $bz+1/z$. The finite congruence fibers and exact counts are derived here. -/
public theorem quadratic_multiplier_fibers_at_three_five_power_precisions :
    let modu (i : Fin 3) : ℕ := ![125, 625, 3125] i
    let unitC (i : Fin 3) (b : ℕ) : Prop := b < modu i ∧ b % 5 ≠ 0
    let sig (i : Fin 3) (b : ℕ) : ℕ × ℕ :=
      let m := modu i;
      let a := 2 * b + m - 1;
      let t := ((b : ZMod m)⁻¹).val;
      ((2 * a + t) % m, (a * a + 2 * a * t) % m)
    let domainC (i : Fin 3) : Finset ℕ := (Finset.range (modu i)).filter (fun b ↦ b % 5 ≠ 0)
    let fiber (i : Fin 3) (v : ℕ × ℕ) : Finset ℕ := (domainC i).filter (fun b ↦ sig i b = v)
    let numS (i : Fin 3) (k : ℕ) : ℕ :=
      (((domainC i).image (sig i)).filter (fun v ↦ (fiber i v).card = k)).card
    let width (i : Fin 3) (j : Fin 4) : ℕ :=
      ![(![1, 5, 10, 0] : Fin 4 → ℕ), (![1, 5, 25, 0] : Fin 4 → ℕ),
          (![1, 5, 25, 50] : Fin 4 → ℕ)]
        i j
    let cuspV (i : Fin 3) : ℕ × ℕ := (modu i - 6, 12)
    let peak (i : Fin 3) : ℕ := ![10, 25, 50] i
    let pmax (i : Fin 3) : List (ℕ × ℕ) :=
      ![([(69, 12), (44, 12)] : List (ℕ × ℕ)), ([(619, 12)] : List (ℕ × ℕ)),
          ([(1869, 12), (1244, 12)] : List (ℕ × ℕ))]
        i
    let mass (i : Fin 3) (j : Fin 4) : ℕ :=
      ![(![75, 1, 2, 0] : Fin 4 → ℕ), (![375, 20, 1, 0] : Fin 4 → ℕ),
          (![1875, 100, 1, 2] : Fin 4 → ℕ)]
        i j
    (∀ i : Fin 3,
        ∀ b c : ℕ,
          unitC i b →
            unitC i c →
              let z : ZMod (modu i) := b;
              let w : ZMod (modu i) := c;
              (sig i b = sig i c ↔
                (z - w) * (4 * z * w - 1) = 0 ∧
                  (z - w) * (4 * z * w * (z + w - 1) + 2) = 0)) ∧
      (∀ i : Fin 3, ∀ j : Fin 4, 0 < width i j → numS i (width i j) = mass i j) ∧
        ∀ i : Fin 3,
          ∀ b ∈ domainC i,
            (sig i b = cuspV i ↔ (2 * b + 1) % (![25, 25, 125] i) = 0) ∧
              (1 < (fiber i (sig i b)).card → b % 5 = 2) ∧
                (fiber i (sig i b)).card ≤ peak i ∧
                  ((fiber i (sig i b)).card = peak i ↔ sig i b ∈ pmax i) ∧
                    (fiber i (sig i b)).card ∈ List.ofFn (width i) := by
  intro modu unitC sig domainC fiber numS width cuspV peak pmax mass
  exact allC

end MetaMathlibExt
