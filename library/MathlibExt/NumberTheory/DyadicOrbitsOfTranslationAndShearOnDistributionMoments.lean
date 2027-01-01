/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Finite orbits on dyadic distribution moments
-/
namespace DyadicMomentOrbits
open Finset
private def walk {X : Type*} (T : Bool → X → X) (w : List Bool) (x : X) : X :=
  w.foldl (fun v b => T b v) x

private def word (v : ℕ) : List Bool :=
  (List.range v.log2).map fun k => v.testBit k

private def reach {X : Type*} (T : Bool → X → X) (x y : X) : Prop :=
  ∃ w : List Bool, walk T w x = y

private lemma certify {X I : Type*} (T : Bool → X → X) (f : X → I) (r : I → X)
    (b c : X → ℕ)
    (h :
      ∀ x,
        f (T false x) = f x ∧
          f (T true x) = f x ∧
            walk T (word (b x)) x = r (f x) ∧ walk T (word (c x)) (r (f x)) = x)
    (x y : X) : f x = f y ↔ reach T x y := by
  constructor
  · intro e; refine ⟨word (b x) ++ word (c y), ?_⟩; unfold walk; rw [List.foldl_append]
    change walk T (word (c y)) (walk T (word (b x)) x) = y
    rw [(h x).2.2.1, e, (h y).2.2.2]
  · rintro ⟨w, rfl⟩
    induction w generalizing x with
    | nil => rfl
    | cons b w ih =>
      change f x = f (walk T w (T b x)); rw [← ih]; cases b
      · exact (h x).1.symm
      · exact (h x).2.1.symm

private lemma fiber {X I : Type*} [Fintype X] [DecidableEq I] (f : X → I) (b : X → ℕ)
    (d : I → ℕ) (g : I → ℕ → X) (l : ∀ x, b x < d (f x) ∧ g (f x) (b x) = x)
    (r : ∀ i k, k < d i → f (g i k) = i ∧ b (g i k) = k) (i : I) :
    ((univ : Finset X).filter fun v => f v = i).card = d i := by
  let e : { x // f x = i } ≃ Fin (d i) :=
    { toFun := fun x => ⟨b x.val, by simpa only [x.property] using (l x.val).1⟩,
      invFun := fun k => ⟨g i k.val, (r i k.val k.isLt).1⟩,
      left_inv := by
        intro x; apply Subtype.ext; change g i (b x.val) = x.val
        simpa only [x.property] using (l x.val).2,
      right_inv := by intro k; apply Fin.ext; exact (r i k.val k.isLt).2 }
  rw [← Fintype.card_subtype]; simpa using Fintype.card_congr e

private abbrev U :=
  Fin 8 × Fin 4 × Fin 2

private abbrev V :=
  Fin 16 × Fin 8 × Fin 4 × Fin 2

private def tU (b : Bool) (x : U) : U :=
  let a := x.1.val
  let c := x.2.1.val
  let d := x.2.2.val
  if b then (x.1, Fin.ofNat 4 (c + 2 * d), x.2.2)
  else (x.1, Fin.ofNat 4 (a + c), Fin.ofNat 2 (a + 2 * c + d))

private def tV (b : Bool) (x : V) : V :=
  let a := x.1.val
  let c := x.2.1.val
  let d := x.2.2.1.val
  let g := x.2.2.2.val
  if b then (x.1, Fin.ofNat 8 (c + 2 * d + 4 * g), x.2.2.1, x.2.2.2)
  else
    (x.1, Fin.ofNat 8 (a + c), Fin.ofNat 4 (a + 2 * c + d),
      Fin.ofNat 2 (a + 3 * c + 3 * d + g))

private def reduce (x : V) : U :=
  (Fin.ofNat 8 x.1.val, Fin.ofNat 4 x.2.1.val, Fin.ofNat 2 x.2.2.1.val)

private def codeU (x : U) : ℕ :=
  x.1.val + 8 * (x.2.1.val + 4 * x.2.2.val)

private def codeV (x : V) : ℕ :=
  x.1.val + 16 * (x.2.1.val + 8 * (x.2.2.1.val + 4 * x.2.2.2.val))

private def readU (n : ℕ) : U :=
  (Fin.ofNat 8 n, Fin.ofNat 4 (n / 8), Fin.ofNat 2 (n / 32))

private def readV (n : ℕ) : V :=
  (Fin.ofNat 16 n, Fin.ofNat 8 (n / 16), Fin.ofNat 4 (n / 128), Fin.ofNat 2 (n / 512))

private def tabidU : Fin 4 → ℕ :=
  ![0xf0e0d0c0b0a09080706050403020100, 0xf0e0d130b0a09120706051103020110,
    0x71b051a031901180f170d160b150914, 0x71b051a031901180f170d160b150914]

private def idU (n : ℕ) : ℕ :=
  (tabidU ⟨(n / 16) % 4, by omega⟩ >>> (8 * (n % 16))) % 256

private def tabslU : Fin 4 → ℕ :=
  ![0x0, 0x450450450450, 0x608608218218, 0x259259649649]

private def slU (n : ℕ) : ℕ :=
  (tabslU ⟨(n / 16) % 4, by omega⟩ >>> (3 * (n % 16))) % 8

private def tabfwU : Fin 4 → ℕ :=
  ![0x1010101010101010101010101010101, 0x4020401040204010402040104020401,
    0x6010201060102010201060102010601, 0x2020603020206030602020306020203]

private def fwU (n : ℕ) : ℕ :=
  (tabfwU ⟨(n / 16) % 4, by omega⟩ >>> (8 * (n % 16))) % 256

private def tabbkU : Fin 4 → ℕ :=
  ![0x1010101010101010101010101010101, 0x4020401040204010402040104020401,
    0x2010501020105010501020105010201, 0x5020203050202030202050302020503]

private def bkU (n : ℕ) : ℕ :=
  (tabbkU ⟨(n / 16) % 4, by omega⟩ >>> (8 * (n % 16))) % 256

private def tabszU : Fin 2 → ℕ :=
  ![0x4241424142414241, 0x222222221111]

private def szU (n : ℕ) : ℕ :=
  (tabszU ⟨(n / 16) % 2, by omega⟩ >>> (4 * (n % 16))) % 16

private def tabrtU : Fin 2 → ℕ :=
  ![0x3c0e0340c02c0a0240801c060140400c0200400, 0xb82c0a82809824088200701805010]

private def rtU (n : ℕ) : ℕ :=
  (tabrtU ⟨(n / 16) % 2, by omega⟩ >>> (10 * (n % 16))) % 1024

private def tabmbU : Fin 7 → ℕ :=
  ![0xac130ec0300802048020e4110a4010000000000, 0xbc170fc0701806058060f4150b4050100401004,
    0xcc1b08c0b0280a0680a084190c4090200802008, 0xdc1f09c0f0380e0780e0941d0d40d0300c0300c,
    0x701c0701c060180601805014050140401004010, 0x98260d826090240d024088220c822080200c020,
    0xb82e0f82e0b02c0f02c0a82a0e82a0a0280e028]

private def mbU (n : ℕ) : ℕ :=
  (tabmbU ⟨(n / 16) % 7, by omega⟩ >>> (10 * (n % 16))) % 1024

private def clsU (x : U) : Fin 28 :=
  ⟨idU (codeU x) % 28, by omega⟩

private def sizeU (j : Fin 28) : ℕ :=
  szU j.val

private def repU (i : Fin 28) : U :=
  readU (rtU i.val)

private def slotU (x : U) : ℕ :=
  slU (codeU x)

private def atU (i : Fin 28) (k : ℕ) : U :=
  readU (mbU (4 * i.val + k))

private def validU (x : U) : Prop :=
  let i := clsU x
  clsU (tU false x) = i ∧
    clsU (tU true x) = i ∧
      walk tU (word (bkU (codeU x))) x = repU i ∧
        walk tU (word (fwU (codeU x))) (repU i) = x

private instance instDyadicUPathTicket (x : U) : Decidable (validU x) := by
  unfold validU
  infer_instance

private lemma okU : ∀ x : U, validU x := by decide +kernel

private lemma indicesU :
    (∀ x : U, slotU x < sizeU (clsU x) ∧ atU (clsU x) (slotU x) = x) ∧
      (∀ i : Fin 28,
        sizeU i ≤ 4 ∧
          ∀ k : Fin 4,
            k.val < sizeU i → clsU (atU i k.val) = i ∧ slotU (atU i k.val) = k.val) :=
  by refine ⟨by decide +kernel, by decide +kernel⟩

private lemma cardU (i : Fin 28) :
    ((univ : Finset U).filter fun x => clsU x = i).card = sizeU i :=
  fiber clsU slotU sizeU atU indicesU.1
    (fun j k h => (indicesU.2 j).2 ⟨k, by have := (indicesU.2 j).1; omega⟩ h) i

private lemma orbitU (x y : U) : clsU x = clsU y ↔ reach tU x y :=
  certify tU clsU repU (fun v => bkU (codeU v)) (fun v => fwU (codeU v)) okU x y

private def tabidV : Fin 64 → ℕ :=
  ![0xf0e0d0c0b0a09080706050403020100, 0x1f1e1d1c1b1a19181716151413121110,
    0xf270d260b2509240723052203210120, 0x1f2f1d2e1b2d192c172b152a13291128,
    0xf0e0d0c0b0a09310706050403020130, 0x1f1e1d351b1a19341716153313121132,
    0xf270d260b2509370723052203210136, 0x1f2f1d3b1b2d193a172b153913291138,
    0x1f4746451b4443421741403f133e3d3c, 0x57565554535251504f4e4d4c4b4a4948,
    0x1f4746451b4443421741403f133e3d3c, 0x57565554535251504f4e4d4c4b4a4948,
    0x1f4746451b4443421741403f133e3d3c, 0x57565554535251504f4e4d4c4b4a4948,
    0x1f4746451b4443421741403f133e3d3c, 0x57565554535251504f4e4d4c4b4a4948,
    0x6327626160255f5e5d235c5b5a215958, 0x6f6e466d6c6b436a6968406766653d64,
    0x630e6273600a5f725d065c715a025970, 0x6f7b467a6c7943786977407666753d74,
    0x6327626160255f5e5d235c5b5a215958, 0x6f6e466d6c6b436a6968406766653d64,
    0x630e6273600a5f725d065c715a025970, 0x6f7b467a6c7943786977407666753d74,
    0x6f831d826c811980697f157e667d117c, 0x8f8e8d548c8b8a508988874c86858448,
    0x6f831d826c811980697f157e667d117c, 0x8f8e8d548c8b8a508988874c86858448,
    0x6f831d826c811980697f157e667d117c, 0x8f8e8d548c8b8a508988874c86858448,
    0x6f831d826c811980697f157e667d117c, 0x8f8e8d548c8b8a508988874c86858448,
    0x8f9755968c95519489934d9286914990, 0x9f2f9e6d9d2d9c6a9b2b9a6799299864,
    0x8fa755a68ca551a489a34da286a149a0, 0x9f1e9e7a9d1a9c789b169a7699129874,
    0x8f9755968c95519489934d9286914990, 0x9f2f9e6d9d2d9c6a9b2b9a6799299864,
    0x8fa755a68ca551a489a34da286a149a0, 0x9f1e9e7a9d1a9c789b169a7699129874,
    0x9f83ab459d81aa429b7fa93f997da83c, 0x63b30db260b109b05daf05ae5aad01ac,
    0x9f83ab459d81aa429b7fa93f997da83c, 0x63b30db260b109b05daf05ae5aad01ac,
    0x9f83ab459d81aa429b7fa93f997da83c, 0x63b30db260b109b05daf05ae5aad01ac,
    0x9f83ab459d81aa429b7fa93f997da83c, 0x63b30db260b109b05daf05ae5aad01ac,
    0x57a78db753a58ab64fa387b54ba184b4, 0xbb7bab35ba79aa18b977a933b875a810,
    0x57978dbf53958abe4f9387bd4b9184bc, 0xbb6eab3bba6baa2cb968a939b865a828,
    0x57a78db753a58ac14fa387b54ba184c0, 0xbb7bab1cba79aa34b977a914b875a832,
    0x57978dbf53958ac34f9387bd4b9184c2, 0xbb6eab2eba6baa3ab968a92ab865a838,
    0xbb479e82ba449c80b9419a7eb83e987c, 0xfc762b20bc65fb007c55cae03c459ac,
    0xbb479e82ba449c80b9419a7eb83e987c, 0xfc762b20bc65fb007c55cae03c459ac,
    0xbb479e82ba449c80b9419a7eb83e987c, 0xfc762b20bc65fb007c55cae03c459ac,
    0xbb479e82ba449c80b9419a7eb83e987c, 0xfc762b20bc65fb007c55cae03c459ac]

private def idV (n : ℕ) : ℕ :=
  (tabidV ⟨(n / 16) % 64, by omega⟩ >>> (8 * (n % 16))) % 256

private def tabslV : Fin 64 → ℕ :=
  ![0x0, 0x0, 0xe10e10e10e10, 0xe10e10e10e10, 0xcb1cb0cb1cb0, 0xcb0cb0cb0cb0,
    0x4b94b84b94b8, 0x4b84b84b84b8, 0x200a00200a00, 0x0, 0x692892692892, 0x492452492452,
    0xaed2edaed2ed, 0xaedaadaedaad, 0x9b67b69b67b6, 0x6766f66766f6, 0x400c00400c0,
    0x18008018008, 0xcd8c58cd8c58, 0xc38c20c38c20, 0x4d14514d1451, 0x48a49a48a49a,
    0x6716f16716f1, 0x6a26ba6a26ba, 0x220a18220a18, 0x7001007001, 0xfae98efae98e,
    0xcdbc5ccdbc5c, 0xadd2e5add2e5, 0xaa9aefaa9aef, 0x88aeaa88aeaa, 0x454493454493,
    0x220638220638, 0x430c10430c1, 0xe18808e18808, 0xcdbc59cdbc59, 0x6b92a16b92a1,
    0x4d14534d1453, 0x889e99889e99, 0x6716f36716f3, 0x3c7b013c7b01, 0xe28808e28808,
    0xf5b85cf5b85c, 0xade266ade266, 0xb293efb293ef, 0x88deed88deed, 0x854f53854f53,
    0x262a9a262a9a, 0x270ee0270ee0, 0x790c90790c9, 0x8f8c488f8c48, 0xee1e71ee1e71,
    0xee1270ee1270, 0xcc9c79cc9c79, 0xc498f8c498f8, 0x4714e14714e1, 0x327bf9327bf9,
    0x62f80962f809, 0x76c84b76c84b, 0xabc263abc263, 0xbf9327bf9327, 0x8c96af8c96af,
    0x84b76c84b76c, 0x263afc263afc]

private def slV (n : ℕ) : ℕ :=
  (tabslV ⟨(n / 16) % 64, by omega⟩ >>> (3 * (n % 16))) % 8

private def tabfwV : Fin 64 → ℕ :=
  ![0x1010101010101010101010101010101, 0x1010101010101010101010101010101,
    0x16010401160104011601040116010401, 0x16010401160104011601040116010401,
    0x10041002100410011004100210041001, 0x10041001100410011004100110041001,
    0x4041602040416010404160204041601, 0x4041601040416010404160104041601,
    0x20101010e010101020101010e010101, 0x1010101010101010101010101010101,
    0x6030303080303030603030308030303, 0x3030303030203030303030303020303,
    0xe040707020407070e04070702040707, 0x7040707070407070704070707040707,
    0x80c0a0a060c0a0a080c0a0a060c0a0a, 0x4020a0a04080a0a04020a0a04080a0a,
    0x1020101010601010102010101060101, 0x1010601010102010101060101010201,
    0xc0604010c0204010c0604010c020401, 0xc010d010c0105010c010d010c010501,
    0x3060302030203030306030203020303, 0x3030203030306030303020303030603,
    0x4020c0204060c0304020c0204060c03, 0x403050304030d030403050304030d03,
    0x2010801050106010201080105010601, 0x101010e010101020101010e01010102,
    0xd0c0e0a060c020a0d0c0e0a060c020a, 0xa0804060a0204050a0804060a020405,
    0x5040607020408070504060702040807, 0x70407020704070e070407020704070e,
    0x60302030d030e03060302030d030e03, 0x3020305030303060302030503030306,
    0x201050106010d010201050106010d01, 0x1020106010601020102010601060102,
    0xd010601050102010d01060105010201, 0xc0604060c0204020c0604060c020402,
    0x6030d020203050306030d0202030503, 0x3060302030203060306030203020306,
    0x50302020d030603050302020d030603, 0x4020c0204060c0604020c0204060c06,
    0x218010e050601020218010e05060102, 0xd010e01060102010d010e0106010201,
    0xd080406060204050d08040606020405, 0x508060a0202080a0508060a0202080a,
    0x50607020218070e050607020218070e, 0x60402070d040e07060402070d040e07,
    0x60203050d080306060203050d080306, 0x2020803050306030202080305030603,
    0x20208010b050501020208010b050501, 0x1020b020105020201020b0201050202,
    0x5050b010802020105050b0108020201, 0x16050502160208021605050216020802,
    0xb050502020208010b05050202020801, 0x1005020210020b021005020210020b02,
    0x802020205050b010802020205050b01, 0x4020802040505020402080204050502,
    0x206060e0e180d020206060e0e180d02, 0x601050e080102020601050e08010202,
    0x6080505080202060608050508020206, 0xe030d05020206060e030d0502020606,
    0xe180d020206060e0e180d020206060e, 0x80402020604050e080402020604050e,
    0x8020206060805050802020606080505, 0x20206060e080d05020206060e080d05]

private def fwV (n : ℕ) : ℕ :=
  (tabfwV ⟨(n / 16) % 64, by omega⟩ >>> (8 * (n % 16))) % 256

private def tabbkV : Fin 64 → ℕ :=
  ![0x1010101010101010101010101010101, 0x1010101010101010101010101010101,
    0x4011601040116010401160104011601, 0x4011601040116010401160104011601,
    0x10041002100410011004100210041001, 0x10041001100410011004100110041001,
    0x16040402160404011604040216040401, 0x16040401160404011604040116040401,
    0x5010101080101010501010108010101, 0x1010101010101010101010101010101,
    0x20c0a0a0b0c0a0a020c0a0a0b0c0a0a, 0x4020a0a04080a0a04020a0a04080a0a,
    0x8040707050407070804070705040707, 0x7040707070407070704070707040707,
    0xb030303020303030b03030302030303, 0x3030303030203030303030303020303,
    0x1050101010201010105010101020101, 0x101060101010d010101060101010d01,
    0x4020c0104050c0104020c0104050c01, 0x4010201040105010401020104010501,
    0x3020302030503030302030203050303, 0x3030d030303060303030d0303030603,
    0xc0504020c0204030c0504020c020403, 0xc0305030c0302030c0305030c030203,
    0xd010b01050102010d010b0105010201, 0x101010e010101020101010e01010102,
    0x2030803060305030203080306030503, 0x3020306030303050302030603030305,
    0x50402070d040b07050402070d040b07, 0x70407020704070e070407020704070e,
    0x60c050a020c080a060c050a020c080a, 0xa0804050a0204060a0804050a020406,
    0xd010501060102010d01050106010201, 0x1050106010201020105010601020102,
    0x201060105010d010201060105010d01, 0x4020c0604050c0204020c0604050c02,
    0x60302020d030503060302020d030503, 0x3020302030503060302030203050306,
    0x5030d020203060305030d0202030603, 0xc0504020c0204060c0504020c020406,
    0xd18010e050601020d18010e05060102, 0x2010801060105010201080106010501,
    0x2020306060803050202030606080305, 0x50202030d030b03050202030d030b03,
    0x50607020d18070e050607020d18070e, 0x6040507020408070604050702040807,
    0x6080405020204060608040502020406, 0xd080b0a0502020a0d080b0a0502020a,
    0x6060e010802020106060e0108020201, 0x1060802010206020106080201020602,
    0x20208010e060601020208010e060601, 0x402020204060e020402020204060e02,
    0x802020206060e010802020206060e01, 0x10020602100608021002060210060802,
    0xe060602020208010e06060202020801, 0x16060e021602020216060e0216020202,
    0x506060e081802020506060e08180202, 0x201050e0b010d020201050e0b010d02,
    0x20205050b080d06020205050b080d06, 0x8020205050806060802020505080606,
    0x81802020506060e081802020506060e, 0xb040d020204050e0b040d020204050e,
    0xb080d06020205050b080d0602020505, 0x5030606080202050503060608020205]

private def bkV (n : ℕ) : ℕ :=
  (tabbkV ⟨(n / 16) % 64, by omega⟩ >>> (8 * (n % 16))) % 256

private def tabszV : Fin 13 → ℕ :=
  ![0x8482848184828481, 0x8482848284828482, 0x4242424242414241, 0x8888222211222211,
    0x8488848888888888, 0x8288288284888488, 0x8448448448448828, 0x8888444444442222,
    0x8488488488488888, 0x8888888842424242, 0x4848888842424242, 0x2121888821214848,
    0x44441111]

private def szV (n : ℕ) : ℕ :=
  (tabszV ⟨(n / 16) % 13, by omega⟩ >>> (4 * (n % 16))) % 16

private def tabrtV : Fin 13 → ℕ :=
  ![0x3c0e0340c02c0a0240801c060140400c0200400, 0x7c1e0741c06c1a0641805c160541404c1204410,
    0xf83c0e8380d8340c8300b82c0a8280982408820, 0x21082204801f0781d0701a060170581505012040,
    0x25c962549424c92244902388d2308a2248821885,
    0x4250841d05411034050027c9e2749c26c9a26498,
    0x47d1e4711b4691845d16451134491043d0d4310b,
    0x61984609804f93c4e9384d9344c9304b12849120,
    0x67d9e6759b6699965d9665593649916398c62988,
    0x87e1d86e1985e1584e1183a0c82a0881a0480a00,
    0xa5a94a4a90a3689a16818ba2c8aa2889a2488a20,
    0xcb328c9320c7f1bc5f13c3308c1300a7a9ca6a98, 0xe7b9ae5b92da360d2340]

private def rtV (n : ℕ) : ℕ :=
  (tabrtV ⟨(n / 16) % 13, by omega⟩ >>> (10 * (n % 16))) % 1024

private def tabmbV : Fin 100 → ℕ :=
  ![0x18441b46b1bc421a440100000000000000000000, 0x8c43fcf93f4c63ecc0300802008025884248802,
    0x19445a56f5ad425b540501004010040100411004, 0x9c47edfd7e5c67fdc0701806018064984659806,
    0x1a449b66b9be429a640902008020080200802008, 0xac4bfef9bf6c6beec0b0280a0280a5a84a4a80a,
    0x1b44da76fdaf42db740d0300c0300c0300c1300c, 0xbc4feffdfe7c6fffc0f0380e0380e4b84e5b80e,
    0x1c451785c16043168411040100401004010c4010, 0xcc5320ca338c7330c1304812048129c8528c812,
    0x1d455695857143579415050140501405014d5014, 0xdc5731ce729c7721c1705816058168d8569d816,
    0x1e4597a5c9624396a419060180601806018c6018, 0xec5b22cab3ac7b32c1b0681a0681a9e85a8e81a,
    0x1f45d6b58d7343d7b41d0701c0701c0701cd701c, 0xfc5f33cef2bc7f23c1f0781e0781e8f85e9f81e,
    0x882208822408625082208020080200802008020, 0x982609826518664182609024090240902419024,
    0xa82a0a82a4286a5282a0a0280a0280a0280a028, 0xb82e0b82e5386e4382e0b02c0b02c0b02c1b02c,
    0xc8320c83284872948320c0300c0300c030cc030, 0xd8360d83695876858360d0340d0340d034dd034,
    0xe83a0e83a8687a9683a0e0380e0380e038ce038, 0xf83e0f83e9787e8783e0f03c0f03c0f03cdf03c,
    0x1204812048120481204810040100401004010040,
    0x150541505415054c5054140501405014050d4050,
    0x1705c1705c1705cc705c160581605816058d6058,
    0x1a0681a0681a0681a06818060180601806018060,
    0x1d0741d0741d074cd0741c0701c0701c070dc070,
    0x1f07c1f07c1f07ccf07c1e0781e0781e078de078,
    0x5c4e130531544a144481b00e0302a0b80a0a0080,
    0xa10e4312e4a90a4b1084e08e2f8bc2308a2e8882,
    0xf18e6e9b86318a6f98864d4e531575454a555485,
    0x5e4e932539564a946489b20e8322a8ba0a8a2088,
    0xa30ec332ecab0acb308ce28eafabca328aaea88a,
    0xf38eeebb8e338aefb88e4f4ed3357d474ad5748d,
    0x804f134641984b188491740f0341b07c0b064090,
    0xc0f2334f633ccb3d0c9324892248923c8d22c892,
    0x914f535605894b599495650f4351f46d0b475094,
    0xd1f6735f273dcb7c1c972589625896358b63d896,
    0x824f9366499a4b98a499760f8361b87e0b866098,
    0xc2f2b36f6b3ecbbd2c9b2689a2689a3e8da2e89a,
    0x934fd3760d8b4bd9b49d670fc371fc6f0bc7709c,
    0xd3f6f37f2f3fcbfc3c9f2789e2789e378be3f89e,
    0xfc561f47b148541e450140100401004010050100,
    0x41104411044110451104b4d23bce9358d43acd03,
    0xa5d27aded759d47bdd07ed565e57f549545f5505,
    0xfe569f67b94a549e650942108421084210852108,
    0x4310c4310c4310c5310cb6d2bbee9b5ad4baed0b,
    0xa7d2fafedf5bd4fbfd0fef56de77fd4b54df750d,
    0x4491244912dc952cc91244110441109415084110,
    0x4511445114851549511478d3360da35cd5370d13,
    0x69d3771de75dd5761d174591645916cd956dd916,
    0x4691a4691ade95ace91a46118461189615886118,
    0x4711c4711c8715c9711c7ad3b62dab5ed5b72d1b,
    0x6bd3f73def5fd5f63d1f4791e4791ecf95edf91e,
    0x4912449124491245912448120481204812058120,
    0x4b12c4b12c4b12c5b12c4a1284a1284a1285a128,
    0x4c9324c932c4972d49324c1304c1309c1708c130,
    0x4d9364d936d5976c59364d1344d1348d1749d134,
    0x4e93a4e93ac697ad693a4e1384e1389e1788e138,
    0x4f93e4f93ed797ec793e4f13c4f13c8f17c9f13c,
    0xb09a2b8a82709e2a8982f01a0703e0e81e0e0180,
    0xa19a6a9ac6719e6b9986e11a4713a4f91e4f1184,
    0xb29aabaa8a729eaaa98af21a8723e8ea1e8e2188,
    0xa39aeabace739eebb98ee31ac733acfb1ecf318c,
    0x6499264992749f26c992d8741747016c5f1c8591,
    0xc9705757456d5f5d959598db374e2380df390d93,
    0x89db775e6791df781d9765996659966d9d67d996,
    0x6699a6699a769fa6e99ada749767096e5f9ca599,
    0xcb70d7774d6f5fddb59d9adbb76e2b82dfb92d9b,
    0x8bdbf77e6f93dff83d9f6799e6799e6f9de7f99e,
    0x80a0280a02d8a42c8a0280200802008020090200,
    0x81a0681a06c9a46d9a0681204812048120491204,
    0x82a0a82a0adaa4acaa0a82208822088220892208,
    0x83a0e83a0ecba4edba0e8320c8320c8320c9320c,
    0xb8e33a0ea39ce53b0e13e0671f87c18c651e8611,
    0xa9e37b1ee79de57a1e17f1675e97858d655f9615,
    0xbae3ba2eab9ee5bb2e1be2679fa7c98e659ea619,
    0xabe3fb3eef9fe5fa3e1ff367deb78d8f65dfb61d,
    0x88a2288a22c0a62d0a2288220882208822098220,
    0x89a2689a26d1a66c1a2689224892248922499224,
    0x8aa2a8aa2ac2a6ad2a2a8a2288a2288a2289a228,
    0x8ba2e8ba2ed3a6ec3a2e8b22c8b22c8b22c9b22c,
    0xc5775b1735a96e5d5685d4731b0771a86e1c4681,
    0xc777db373dab6edd768dd6739b2779aa6e9c6689,
    0xa4a92a4a92b4af2aca92f42b0b43f0ec2f0e4290,
    0xa5a96a5a96adad6bda96e52b4b53b4fd2f4f5294,
    0xa6a9aa6a9ab6afaaea9af62b8b63f8ee2f8e6298,
    0xa7a9ea7a9eafadebfa9ee72bcb73bcff2fcf729c,
    0xc1304c1304c1304d1304c0300c0300c0300c0300,
    0xc330cc330cc330cd330cc2308c2308c2308c2308,
    0xcdf57f1fe7e9f77e1f17ccf53e0fa3f8f73f0f13,
    0xcff5ff3fefebf7fe3f1fcef5be2fabfaf7bf2f1b,
    0xc9324c9324c9324d9324c8320c8320c8320c8320,
    0xcb32ccb32ccb32cdb32cca328ca328ca328ca328,
    0xd2348d2348d2348d2348d0340d0340d0340d0340,
    0xda368da368da368da368d8360d8360d8360d8360,
    0xe5b96e5b96f5bb6fdb96e4b92e4b92fcbd2ecb92,
    0xe7b9ee7b9ef7bbeffb9ee6b9ae6b9afebdaeeb9a]

private def mbV (n : ℕ) : ℕ :=
  (tabmbV ⟨(n / 16) % 100, by omega⟩ >>> (10 * (n % 16))) % 1024

private def clsV (x : V) : Fin 200 :=
  ⟨idV (codeV x) % 200, by omega⟩

private def sizeV (j : Fin 200) : ℕ :=
  szV j.val

private def repV (i : Fin 200) : V :=
  readV (rtV i.val)

private def slotV (x : V) : ℕ :=
  slV (codeV x)

private def atV (i : Fin 200) (k : ℕ) : V :=
  readV (mbV (8 * i.val + k))

private def validV (x : V) : Prop :=
  let i := clsV x
  clsV (tV false x) = i ∧
    clsV (tV true x) = i ∧
      walk tV (word (bkV (codeV x))) x = repV i ∧
        walk tV (word (fwV (codeV x))) (repV i) = x

private instance instDyadicVPathTicket (x : V) : Decidable (validV x) := by
  unfold validV
  infer_instance

private lemma okV : ∀ x : V, validV x := by decide +kernel

private lemma indicesV :
    (∀ x : V, slotV x < sizeV (clsV x) ∧ atV (clsV x) (slotV x) = x) ∧
      (∀ i : Fin 200,
        sizeV i ≤ 8 ∧
          ∀ k : Fin 8,
            k.val < sizeV i → clsV (atV i k.val) = i ∧ slotV (atV i k.val) = k.val) :=
  by refine ⟨by decide +kernel, by decide +kernel⟩

private lemma cardV (i : Fin 200) :
    ((univ : Finset V).filter fun x => clsV x = i).card = sizeV i :=
  fiber clsV slotV sizeV atV indicesV.1
    (fun j k h => (indicesV.2 j).2 ⟨k, by have := (indicesV.2 j).1; omega⟩ h) i

private lemma orbitV (x y : V) : clsV x = clsV y ↔ reach tV x y :=
  certify tV clsV repV (fun v => bkV (codeV v)) (fun v => fwV (codeV v)) okV x y

private def down (j : Fin 200) : Fin 28 :=
  clsU (reduce (repV j))

private def hist {n : ℕ} (s : Fin n → ℕ) (k : ℕ) : ℕ :=
  ((univ : Finset (Fin n)).filter fun i => s i = k).card

private def nh (i : Fin 28) (k : ℕ) : ℕ :=
  ((univ : Finset (Fin 200)).filter fun j => down j = i ∧ sizeV j = k).card

private def bins : Fin 6 → Fin 5 → ℕ :=
  ![![1, 8, 4, 0, 0], ![1, 0, 8, 0, 0], ![1, 0, 4, 2, 0], ![2, 0, 0, 8, 0],
    ![2, 0, 0, 0, 4], ![4, 0, 0, 0, 8]]

private def kind (i : Fin 28) : Fin 5 → ℕ :=
  ![sizeU i, nh i 1, nh i 2, nh i 4, nh i 8]

private lemma census :
    (∀ x : V,
        down (clsV x) = clsU (reduce x) ∧ ∀ b : Bool, reduce (tV b x) = tU b (reduce x)) ∧
      (∀ k : Fin 3, hist sizeU (2 ^ k.val) = ![8, 12, 8] k) ∧
        (∀ k : Fin 4, hist sizeV (2 ^ k.val) = ![16, 40, 56, 88] k) ∧
          (∀ b : Bool,
              ((univ : Finset V).filter fun x => tV b x = x).card =
                if b then 256 else 32) ∧
            (∀ j : Fin 6,
              ((univ : Finset (Fin 28)).filter fun i => kind i = bins j).card =
                ![2, 2, 4, 6, 6, 8] j) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro j; fin_cases j <;> decide +kernel

/-- **Dyadic translation and shear orbits on distribution moments.**
For $M=2,3$ let $F_0(M)=\prod_{j=0}^M\mathbf Z/2^{M+1-j}\mathbf Z$. On the
moments $m_j$, translation $z\mapsto z+1$ acts by
$$T(m)_j=\sum_{h=0}^j\binom jh m_h.$$
Shear $z\mapsto z/(1-2z)$ fixes $m_0$ and acts for $j\ge1$ by
$$L(m)_j=\sum_{h=j}^M\binom{h-1}{j-1}2^{h-j}m_h.$$
At $M=2$ there are 8 singleton orbits, 12 of size two and 8 of size four. At
$M=3$ the orbit sizes $1,2,4,8$ occur $16,40,56,88$ times respectively. The
individual fixed sets for translation and shear have sizes 32 and 256 at $M=3$.

Reduction commutes with both operations. Of the eight lower fixed points, two
lift to eight singletons and four size-two orbits each; two lift to eight
size-two orbits each; and four lift to four size-two and two size-four orbits
each. Six lower size-two orbits give eight size-four orbits each; the other six
give four size-eight orbits each. Each lower size-four orbit gives eight
size-eight orbits. Each individual lower point has sixteen lifts.

Source: Robert Pollack, [Overconvergent modular symbols](https://swc-math.github.io/aws/2011/2011PollackNotes.pdf#page=20),
§§4.1–4.2, p. 20, Definition 4.1 and Proposition 4.2. The approximation module
and substitutions are inputs; the two finite orbit decompositions and their
behavior under reduction are derived here. -/
public theorem dyadic_orbits_of_translation_and_shear_on_distribution_moments :
    let U := Fin 8 × Fin 4 × Fin 2
    let V := Fin 16 × Fin 8 × Fin 4 × Fin 2
    let T (b : Bool) (x : U) : U :=
      let a := x.1.val
      let c := x.2.1.val
      let d := x.2.2.val
      if b then (x.1, Fin.ofNat 4 (c + 2 * d), x.2.2)
      else (x.1, Fin.ofNat 4 (a + c), Fin.ofNat 2 (a + 2 * c + d))
    let S (b : Bool) (x : V) : V :=
      let a := x.1.val
      let c := x.2.1.val
      let d := x.2.2.1.val
      let g := x.2.2.2.val
      if b then (x.1, Fin.ofNat 8 (c + 2 * d + 4 * g), x.2.2.1, x.2.2.2)
      else
        (x.1, Fin.ofNat 8 (a + c), Fin.ofNat 4 (a + 2 * c + d),
          Fin.ofNat 2 (a + 3 * c + 3 * d + g))
    let red (x : V) : U :=
      (Fin.ofNat 8 x.1.val, Fin.ofNat 4 x.2.1.val, Fin.ofNat 2 x.2.2.1.val)
    ∃ f : U → Fin 28,
      ∃ g : V → Fin 200,
        ∃ d : Fin 200 → Fin 28,
          (∀ x y : U, f x = f y ↔ ∃ w : List Bool, w.foldl (fun v b => T b v) x = y) ∧
            (∀ x y : V, g x = g y ↔ ∃ w : List Bool, w.foldl (fun v b => S b v) x = y) ∧
              (∀ x : V, d (g x) = f (red x) ∧ ∀ b : Bool, red (S b x) = T b (red x)) ∧
                (∀ b : Bool,
                    ((univ : Finset V).filter fun x => S b x = x).card =
                      if b then 256 else 32) ∧
                  let n (i : Fin 28) := ((univ : Finset U).filter fun x => f x = i).card
                  let m (j : Fin 200) := ((univ : Finset V).filter fun x => g x = j).card
                  (∀ k : Fin 3,
                      ((univ : Finset (Fin 28)).filter fun i => n i = 2 ^ k.val).card =
                        ![8, 12, 8] k) ∧
                    (∀ k : Fin 4,
                        ((univ : Finset (Fin 200)).filter fun j => m j = 2 ^ k.val).card =
                          ![16, 40, 56, 88] k) ∧
                      let lifts (i : Fin 28) (k : ℕ) :=
                        ((univ : Finset (Fin 200)).filter fun j =>
                            d j = i ∧ m j = k).card
                      let p (i : Fin 28) : Fin 5 → ℕ :=
                        ![n i, lifts i 1, lifts i 2, lifts i 4, lifts i 8]
                      ∀ j : Fin 6,
                        ((univ : Finset (Fin 28)).filter fun i =>
                              p i =
                                (![![1, 8, 4, 0, 0], ![1, 0, 8, 0, 0], ![1, 0, 4, 2, 0],
                                      ![2, 0, 0, 8, 0], ![2, 0, 0, 0, 4],
                                      ![4, 0, 0, 0, 8]] :
                                    Fin 6 → Fin 5 → ℕ)
                                  j).card =
                          ![2, 2, 4, 6, 6, 8] j := by
  intro U V T S red
  refine ⟨clsU, clsV, down, orbitU, orbitV, census.1, census.2.2.2.1, ?_⟩; intro n m
  have en : n = sizeU := funext cardU; have em : m = sizeV := funext cardV; rw [en, em]
  exact ⟨census.2.1, census.2.2.1, census.2.2.2.2⟩


end DyadicMomentOrbits
