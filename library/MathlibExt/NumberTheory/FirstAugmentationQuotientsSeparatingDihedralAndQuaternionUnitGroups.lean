/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Units of truncated augmentation algebras of two groups of order eight
-/
namespace AugmentationUnitOrders
open Finset MonoidAlgebra
private abbrev K :=
  ZMod 2

private abbrev J :=
  Fin 8

private abbrev Code :=
  Fin 256

private abbrev L :=
  Fin 5

private def gm (q : Bool) (a b : J) : J :=
  let i := a.val % 4
  let j := a.val / 4
  let k := b.val % 4
  let l := b.val / 4
  Fin.ofNat 8
    (((i + (if j = 0 then k else 4 - k) + (if q then 2 * j * l else 0)) % 4) +
      4 * ((j + l) % 2))

private def bit (w : Code) (j : J) : K :=
  if w.val.testBit j.val then 1 else 0

private def encode (f : J → K) : Code :=
  Fin.ofNat 256 (∑ j : J, if f j = 0 then 0 else 2 ^ j.val)

private lemma encodeBit : ∀ w : Code, encode (bit w) = w := by decide +kernel

private lemma bitEncode : ∀ f : J → K, bit (encode f) = f := by decide +kernel

private def degree (a : J) : ℕ :=
  a.val % 4 + a.val / 4

private def cut (n : ℕ) (w : Code) : Code :=
  encode (fun a => if degree a < n then bit w a else 0)

private def plus (a b : Code) : Code :=
  encode (fun j => bit a j + bit b j)

private def table0 : Array (Array ℕ) :=
  #[#[1, 2, 4, 8, 16, 32, 64, 128], #[2, 4, 8, 0, 32, 64, 128, 0],
    #[4, 8, 0, 0, 64, 128, 0, 0], #[8, 0, 0, 0, 128, 0, 0, 0],
    #[16, 236, 64, 128, 0, 192, 0, 0], #[32, 200, 128, 0, 0, 128, 0, 0],
    #[64, 128, 0, 0, 0, 0, 0, 0], #[128, 0, 0, 0, 0, 0, 0, 0]]

private def groupExpansion : J → Code :=
  ![1, 3, 5, 15, 17, 51, 85, 255]

private def repOfGroup : J → Code :=
  ![1, 3, 5, 15, 17, 51, 85, 255]

private def permCodes : Array ℕ :=
  #[0, 1, 3, 2, 5, 4, 6, 7, 15, 14, 12, 13, 10, 11, 9, 8, 17, 16, 18, 19, 20, 21, 23, 22,
    30, 31, 29, 28, 27, 26, 24, 25, 51, 50, 48, 49, 54, 55, 53, 52, 60, 61, 63, 62, 57,
    56, 58, 59, 34, 35, 33, 32, 39, 38, 36, 37, 45, 44, 46, 47, 40, 41, 43, 42, 85, 84,
    86, 87, 80, 81, 83, 82, 90, 91, 89, 88, 95, 94, 92, 93, 68, 69, 71, 70, 65, 64, 66,
    67, 75, 74, 72, 73, 78, 79, 77, 76, 102, 103, 101, 100, 99, 98, 96, 97, 105, 104, 106,
    107, 108, 109, 111, 110, 119, 118, 116, 117, 114, 115, 113, 112, 120, 121, 123, 122,
    125, 124, 126, 127, 255, 254, 252, 253, 250, 251, 249, 248, 240, 241, 243, 242, 245,
    244, 246, 247, 238, 239, 237, 236, 235, 234, 232, 233, 225, 224, 226, 227, 228, 229,
    231, 230, 204, 205, 207, 206, 201, 200, 202, 203, 195, 194, 192, 193, 198, 199, 197,
    196, 221, 220, 222, 223, 216, 217, 219, 218, 210, 211, 209, 208, 215, 214, 212, 213,
    170, 171, 169, 168, 175, 174, 172, 173, 165, 164, 166, 167, 160, 161, 163, 162, 187,
    186, 184, 185, 190, 191, 189, 188, 180, 181, 183, 182, 177, 176, 178, 179, 153, 152,
    154, 155, 156, 157, 159, 158, 150, 151, 149, 148, 147, 146, 144, 145, 136, 137, 139,
    138, 141, 140, 142, 143, 135, 134, 132, 133, 130, 131, 129, 128]

private def invCodes : Array ℕ :=
  #[0, 1, 3, 2, 5, 4, 6, 7, 15, 14, 12, 13, 10, 11, 9, 8, 17, 16, 18, 19, 20, 21, 23, 22,
    30, 31, 29, 28, 27, 26, 24, 25, 51, 50, 48, 49, 54, 55, 53, 52, 60, 61, 63, 62, 57,
    56, 58, 59, 34, 35, 33, 32, 39, 38, 36, 37, 45, 44, 46, 47, 40, 41, 43, 42, 85, 84,
    86, 87, 80, 81, 83, 82, 90, 91, 89, 88, 95, 94, 92, 93, 68, 69, 71, 70, 65, 64, 66,
    67, 75, 74, 72, 73, 78, 79, 77, 76, 102, 103, 101, 100, 99, 98, 96, 97, 105, 104, 106,
    107, 108, 109, 111, 110, 119, 118, 116, 117, 114, 115, 113, 112, 120, 121, 123, 122,
    125, 124, 126, 127, 255, 254, 252, 253, 250, 251, 249, 248, 240, 241, 243, 242, 245,
    244, 246, 247, 238, 239, 237, 236, 235, 234, 232, 233, 225, 224, 226, 227, 228, 229,
    231, 230, 204, 205, 207, 206, 201, 200, 202, 203, 195, 194, 192, 193, 198, 199, 197,
    196, 221, 220, 222, 223, 216, 217, 219, 218, 210, 211, 209, 208, 215, 214, 212, 213,
    170, 171, 169, 168, 175, 174, 172, 173, 165, 164, 166, 167, 160, 161, 163, 162, 187,
    186, 184, 185, 190, 191, 189, 188, 180, 181, 183, 182, 177, 176, 178, 179, 153, 152,
    154, 155, 156, 157, 159, 158, 150, 151, 149, 148, 147, 146, 144, 145, 136, 137, 139,
    138, 141, 140, 142, 143, 135, 134, 132, 133, 130, 131, 129, 128]

private def table1 : Array (Array ℕ) :=
  #[#[1, 2, 4, 8, 16, 32, 64, 128], #[2, 4, 8, 0, 32, 64, 128, 0],
    #[4, 8, 0, 0, 64, 128, 0, 0], #[8, 0, 0, 0, 128, 0, 0, 0],
    #[16, 236, 64, 128, 4, 200, 0, 0], #[32, 200, 128, 0, 8, 128, 0, 0],
    #[64, 128, 0, 0, 0, 0, 0, 0], #[128, 0, 0, 0, 0, 0, 0, 0]]

private def table (q : Bool) (i j : J) : Code :=
  Fin.ofNat 256 ((((if q then table1 else table0).getD i.val #[]).getD j.val 0))

private def structTest (q : Bool) : Prop :=
  (∀ i j k : J, bit (table q i j) k ≠ 0 → degree i + degree j ≤ degree k) ∧
    ∀ i j k : J,
      (∑ a : J,
          ∑ b : J,
            if gm q a b = k then bit (groupExpansion i) a * bit (groupExpansion j) b
            else 0) =
        ∑ a : J, bit (table q i j) a * bit (groupExpansion a) k

private instance instAugmentStruct (q : Bool) : Decidable (structTest q) := by
  unfold structTest; infer_instance

private lemma checked (q : Bool) : structTest q := by cases q <;> decide +kernel

private def changeBasis (w : Code) : Code :=
  Fin.ofNat 256 (permCodes.getD w.val 0)

private def invBasis (w : Code) : Code :=
  Fin.ofNat 256 (invCodes.getD w.val 0)

private lemma basisTest :
    (∀ w : Code, changeBasis (invBasis w) = w ∧ invBasis (changeBasis w) = w) ∧
      ∀ w : Code,
        ∀ j : J, bit (changeBasis w) j = ∑ k : J, bit w k * bit (groupExpansion k) j :=
  by decide +kernel

private abbrev Alg (G : Type*) [Mul G] :=
  MonoidAlgebra K G

private noncomputable def gval {G : Type*} [Group G] (f : J ≃ G) (w : Code) : Alg G :=
  ∑ j : J, MonoidAlgebra.single (f j) (bit w j)

private noncomputable def bval {G : Type*} [Group G] (f : J ≃ G) (w : Code) : Alg G :=
  gval f (changeBasis w)

private lemma coord {G : Type*} [Group G] (f : J ≃ G) (w : Code) (j : J) :
    (gval f w).coeff (f j) = bit w j := by classical simp [gval, Finsupp.single_apply]

private lemma equivG {G : Type*} [Group G] (f : J ≃ G) : Function.Bijective (gval f) := by
  constructor
  · intro u v e; have eq : bit u = bit v := by funext j; rw [← coord f u, ← coord f v, e]
    exact (encodeBit u).symm.trans ((congrArg encode eq).trans (encodeBit v))
  · intro x; let a := encode fun j => x.coeff (f j); refine ⟨a, ?_⟩; ext g
    obtain ⟨j, rfl⟩ := f.surjective g; rw [coord]; exact congrFun (bitEncode _) j

private lemma equivB {G : Type*} [Group G] (f : J ≃ G) : Function.Bijective (bval f) :=
  (equivG f).comp
    ⟨fun _ _ e =>
      (basisTest.1 _).2.symm.trans ((congrArg invBasis e).trans (basisTest.1 _).2),
      fun w => ⟨_, (basisTest.1 w).1⟩⟩

private noncomputable def bare {G : Type*} [Group G] (f : J ≃ G) (j : J) : Alg G :=
  gval f (groupExpansion j)

private lemma ev {G : Type*} [Group G] (f : J ≃ G) (w : Code) :
    bval f w = ∑ j : J, bit w j • bare f j := by
  classical ext g; obtain ⟨j, rfl⟩ := f.surjective g
  change (gval f (changeBasis w)).coeff (f j) = _; rw [coord, basisTest.2]
  simp only [bare, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coord]

private lemma times {G : Type*} [Group G] (q : Bool) (f : J ≃ G)
    (hm : ∀ a b, f (gm q a b) = f a * f b) (i j : J) :
    bare f i * bare f j = bval f (table q i j) := by
  classical
  apply MonoidAlgebra.ext; apply Finsupp.ext; intro g; obtain ⟨k, rfl⟩ := f.surjective g
  change
    ((∑ a : J, MonoidAlgebra.single (f a) (bit (groupExpansion i) a)) *
            (∑ b : J, MonoidAlgebra.single (f b) (bit (groupExpansion j) b))).coeff
        (f k) =
      (gval f (changeBasis (table q i j))).coeff (f k)
  have eq (a b : J) : (f a * f b = f k) ↔ gm q a b = k := by rw [← hm, f.injective.eq_iff]
  rw [coord, basisTest.2, ← (checked q).2 i j k]
  simp only [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases e : gm q a b = k
  · rw [ite_eq_left e, ite_eq_left ((eq a b).mpr e).symm]
  · rw [ite_eq_right e, ite_eq_right (fun h => e ((eq a b).mp h.symm))]

private def prod (q : Bool) (u v : Code) : Code :=
  encode fun k => ∑ i : J, ∑ j : J, bit u i * bit v j * bit (table q i j) k

private lemma timesAll {G : Type*} [Group G] (q : Bool) (f : J ≃ G)
    (hm : ∀ a b, f (gm q a b) = f a * f b) (u v : Code) :
    bval f u * bval f v = bval f (prod q u v) := by
  rw [ev f u, ev f v, ev f (prod q u v)]
  simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, times q f hm, ev f (table q _ _), Finset.smul_sum, smul_smul,
    prod, bitEncode, Finset.sum_smul, mul_assoc]
  have swap (t : J → J → J → Alg G) :
    (∑ i : J, ∑ j : J, ∑ k : J, t i j k) = ∑ k : J, ∑ i : J, ∑ j : J, t i j k := by
    calc
      _ = ∑ i : J, ∑ k : J, ∑ j : J, t i j k := by
        apply sum_congr rfl; intro i _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  rw [swap]; simp only [mul_left_comm]; apply sum_congr rfl; intro k _
  rw [Finset.sum_comm (f := fun i j =>
      (bit u j * (bit v i * bit (table q j i) k)) • bare f k)]

private lemma plusVal {G : Type*} [Group G] (f : J ≃ G) (u v : Code) :
    bval f (plus u v) = bval f u + bval f v := by
  rw [ev, ev f u, ev f v]
  simp only [plus, bitEncode, add_smul, Finset.sum_add_distrib]

private lemma zeroVal {G : Type*} [Group G] (f : J ≃ G) : bval f 0 = 0 := by
  rw [ev, show bit 0 = 0 by decide +kernel]; simp

private lemma unitVal {G : Type*} [Group G] (f : J ≃ G) (h0 : f 0 = 1) : bval f 1 = 1 := by
  have h : changeBasis 1 = 1 := by decide +kernel
  rw [bval, h, gval, Finset.sum_eq_single (0 : J)]
  · rw [h0]; rfl
  · intro j _ ne
    rw [(by decide +kernel : ∀ k : J, k ≠ 0 → bit 1 k = 0) j ne, MonoidAlgebra.single_zero]
  · simp

private noncomputable abbrev aug (G : Type*) [Group G] : Alg G →+* K :=
  (MonoidAlgebra.lift K K G (1 : G →* K)).toRingHom

private lemma augmentation {G : Type*} [Group G] (f : J ≃ G) (w : Code) :
    aug G (bval f w) = bit w 0 := by
  change MonoidAlgebra.lift K K G (1 : G →* K) (gval f (changeBasis w)) = _
  simp only [gval, map_sum, lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]
  exact (by decide +kernel : ∀ w : Code, (∑ j : J, bit (changeBasis w) j) = bit w 0) w

private def ord (n : ℕ) (w : Code) : Prop :=
  ∀ k : J, degree k < n → bit w k = 0

private lemma ordZero (n : ℕ) : ord n 0 := fun k _ =>
  (by decide +kernel : ∀ k : J, bit 0 k = 0) k

private lemma ordAdd {n : ℕ} {u v : Code} (a : ord n u) (b : ord n v) :
    ord n (plus u v) := by intro k hk; rw [plus, bitEncode, a k hk, b k hk, zero_add]

private lemma ordProd (q : Bool) {m n : ℕ} {u v : Code} (a : ord m u) (b : ord n v) :
    ord (m + n) (prod q u v) := by
  intro k hk; rw [prod, bitEncode]; apply sum_eq_zero; intro i _; apply sum_eq_zero
  intro j _; by_cases hi : degree i < m
  · rw [a i hi, zero_mul, zero_mul]
  · by_cases hj : degree j < n
    · rw [b j hj, mul_zero, zero_mul]
    · have e : bit (table q i j) k = 0 := by
        by_contra z; have := (checked q).1 i j k z
        omega
      rw [e, mul_zero]

private noncomputable def layer {G : Type*} [Group G] (q : Bool) (f : J ≃ G)
    (hm : ∀ a b, f (gm q a b) = f a * f b) (n : ℕ) : Ideal (Alg G)
    where
  carrier := {x | ∃ w : Code, bval f w = x ∧ ord n w}
  zero_mem' := ⟨_, zeroVal f, ordZero n⟩
  add_mem' := by rintro x y ⟨u, rfl, a⟩ ⟨v, rfl, b⟩; exact ⟨_, plusVal f u v, ordAdd a b⟩
  smul_mem' := by
    rintro x y ⟨v, rfl, b⟩; obtain ⟨u, rfl⟩ := (equivB f).surjective x
    exact
      ⟨_, (timesAll q f hm u v).symm, by
        simpa only [Nat.zero_add] using
          (ordProd q (u := u) (m := 0) (fun k h => False.elim (Nat.not_lt_zero _ h)) b)⟩

private lemma layerIff {G : Type*} [Group G] (q : Bool) (f : J ≃ G)
    (hm : ∀ a b, f (gm q a b) = f a * f b) (n : ℕ) (w : Code) :
    bval f w ∈ layer q f hm n ↔ ord n w := by
  constructor
  · rintro ⟨v, e, h⟩; exact (equivB f).injective e ▸ h
  · exact fun h => ⟨w, rfl, h⟩

private lemma powerLe {G : Type*} [Group G] (q : Bool) (f : J ≃ G)
    (hm : ∀ a b, f (gm q a b) = f a * f b) (n : ℕ) :
    (RingHom.ker (aug G)) ^ n ≤ layer q f hm n := by
  have first : (RingHom.ker (aug G)) ≤ layer q f hm 1 := by
    intro x hx
    obtain ⟨u, rfl⟩ := (equivB f).surjective x; apply (layerIff ..).mpr; intro j hj
    have hj' : j = 0 := (by decide +kernel : ∀ j : J, degree j < 1 → j = 0) j hj
    rw [hj', ← augmentation f]; exact hx
  induction n with
  | zero =>
    intro x _; obtain ⟨w, rfl⟩ := (equivB f).surjective x
    exact (layerIff ..).mpr (fun j h => False.elim (Nat.not_lt_zero _ h))
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ]; apply Ideal.mul_le.mpr; rintro a ha b hb
    obtain ⟨u, rfl, hu⟩ := first ha; obtain ⟨v, rfl, hv⟩ := ih hb
    exact
      ⟨_, (timesAll q f hm u v).symm, by
        simpa only [Nat.add_comm 1 n] using ordProd q hu hv⟩

private def monoCode (i : J) : Code :=
  Fin.ofNat 256 (2 ^ i.val)

private def pc (q : Bool) (u : Code) : ℕ → Code
  | 0 => 1
  | n + 1 => prod q (pc q u n) u

private lemma pcSound {G : Type*} [Group G] (q : Bool) (f : J ≃ G)
    (hm : ∀ a b, f (gm q a b) = f a * f b) (h0 : f 0 = 1) (u : Code) (n : ℕ) :
    bval f (pc q u n) = (bval f u) ^ n := by
  induction n with
  | zero => rw [pc, pow_zero, unitVal f h0]
  | succ n ih => rw [pc, ← timesAll q f hm, ih, pow_succ]

private lemma monomialPow {G : Type*} [Group G] (q : Bool) (f : J ≃ G)
    (hm : ∀ a b, f (gm q a b) = f a * f b) (h0 : f 0 = 1) (i : J) :
    bare f i ∈ (RingHom.ker (aug G)) ^ degree i := by
  let a := bval f 2; let b := bval f 16; let I : Ideal (Alg G) := (RingHom.ker (aug G))
  have eq : bare f i = a ^ (i.val % 4) * b ^ (i.val / 4) := by
    have e :
      ∀ q : Bool,
        ∀ i : J,
          changeBasis (prod q (pc q 2 (i.val % 4)) (pc q 16 (i.val / 4))) =
            groupExpansion i :=
      by decide +kernel
    rw [show a ^ (i.val % 4) = bval f (pc q 2 (i.val % 4)) from
        (pcSound q f hm h0 ..).symm,
      show b ^ (i.val / 4) = bval f (pc q 16 (i.val / 4)) from
        (pcSound q f hm h0 ..).symm,
      timesAll q f hm, bval, e]
    rfl
  have ha : a ∈ I := by change aug G (bval f 2) = 0; rw [augmentation]; decide
  have hb : b ∈ I := by change aug G (bval f 16) = 0; rw [augmentation]; decide
  change bare f i ∈ I ^ (i.val % 4 + i.val / 4); rw [eq, Ideal.IsTwoSided.pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha _) (Ideal.pow_mem_pow hb _)

private lemma powerIff {G : Type*} [Group G] (q : Bool) (f : J ≃ G)
    (hm : ∀ a b, f (gm q a b) = f a * f b) (h0 : f 0 = 1) (n : ℕ) (w : Code) :
    bval f w ∈ (RingHom.ker (aug G)) ^ n ↔ ord n w := by
  constructor
  · exact fun h => (layerIff ..).mp (powerLe q f hm n h)
  · intro h; rw [ev]; apply Ideal.sum_mem; intro i _; by_cases lt : degree i < n
    · rw [h i lt, zero_smul]; exact Ideal.zero_mem _
    · by_cases z : bit w i = 0
      · rw [z, zero_smul]; exact Ideal.zero_mem _
      · have one : bit w i = 1 := (by decide : ∀ x : K, x ≠ 0 → x = 1) _ z
        rw [one, one_smul]
        exact Ideal.pow_le_pow_right (Nat.le_of_not_lt lt) (monomialPow q f hm h0 i)

private abbrev Q (G : Type*) [Group G] (n : ℕ) :=
  Alg G ⧸ (RingHom.ker (aug G)) ^ n

private noncomputable def valQ {G : Type*} [Group G] (f : J ≃ G) (n : ℕ) (w : Code) :
    Q G n :=
  Ideal.Quotient.mk _ (bval f w)

private lemma addQ {G : Type*} [Group G] (f : J ≃ G) (n : ℕ) (w v : Code) :
    valQ f n (plus w v) = valQ f n w + valQ f n v := by rw [valQ, plusVal, map_add]; rfl

private lemma mulQ {G : Type*} [Group G] (q : Bool) (f : J ≃ G)
    (hm : ∀ a b, f (gm q a b) = f a * f b) (n : ℕ) (w v : Code) :
    valQ f n (prod q w v) = valQ f n w * valQ f n v := by
  rw [valQ, ← timesAll q f hm, map_mul]; rfl

private lemma negAlg {G : Type*} [Group G] (x : Alg G) : -x = x := by
  ext g
  change -(x.coeff g) = x.coeff g; exact CharTwo.neg_eq _

private lemma cutIff {G : Type*} [Group G] (q : Bool) (f : J ≃ G)
    (hm : ∀ a b, f (gm q a b) = f a * f b) (h0 : f 0 = 1) (n : ℕ) (u v : Code) :
    valQ f n u = valQ f n v ↔ cut n u = cut n v := by
  rw [valQ, valQ, Ideal.Quotient.eq,
    show bval f u - bval f v = bval f (plus u v) by rw [plusVal, sub_eq_add_neg, negAlg],
    powerIff q f hm h0]
  constructor
  · intro a; apply congrArg encode; funext k; by_cases lt : degree k < n
    · have e := a k lt; change bit (encode _) k = 0 at e; rw [bitEncode] at e
      rw [ite_eq_left lt, ite_eq_left lt]; exact (CharTwo.add_eq_zero.mp e)
    · simp only [ite_eq_right lt]
  · intro h k hk; have e := congrArg (fun z : Code => bit z k) h
    change bit (plus u v) k = 0; rw [plus, bitEncode]
    simp only [cut, bitEncode, ite_eq_left hk] at e; rw [e, CharTwo.add_self_eq_zero]

private def normCodes (n : ℕ) : Finset Code :=
  univ.filter (fun c => cut n c = c)

private lemma cutId (n : ℕ) (w : Code) : cut n (cut n w) = cut n w := by
  unfold cut
  apply congrArg encode; funext j; rw [bitEncode]; split_ifs <;> rfl

private noncomputable def chartQ {G : Type*} [Group G] (q : Bool) (f : J ≃ G)
    (hm : ∀ a b, f (gm q a b) = f a * f b) (h0 : f 0 = 1) (n : ℕ) :
    ↥(normCodes n) ≃ Q G n :=
  Equiv.ofBijective (fun w => valQ f n w.val) <|
    by
    constructor
    · intro u v e; apply Subtype.ext; have h := (cutIff q f hm h0 n ..).mp e
      rw [(mem_filter.mp u.property).2, (mem_filter.mp v.property).2] at h; exact h
    · intro y; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨w, rfl⟩ := (equivB f).surjective x
      refine
        ⟨⟨cut n w, mem_filter.mpr ⟨mem_univ _, cutId n w⟩⟩,
          (cutIff q f hm h0 n ..).mpr (cutId n w)⟩

private def squares0 : Array ℕ :=
  #[0, 1, 4, 5, 0, 1, 4, 5, 0, 1, 4, 5, 0, 1, 4, 5, 0, 1, 200, 201, 0, 1, 200, 201, 0, 1,
    200, 201, 0, 1, 200, 201, 128, 129, 12, 13, 128, 129, 12, 13, 128, 129, 12, 13, 128,
    129, 12, 13, 64, 65, 0, 1, 64, 65, 0, 1, 64, 65, 0, 1, 64, 65, 0, 1, 0, 1, 4, 5, 0, 1,
    4, 5, 0, 1, 4, 5, 0, 1, 4, 5, 0, 1, 200, 201, 0, 1, 200, 201, 0, 1, 200, 201, 0, 1,
    200, 201, 128, 129, 12, 13, 128, 129, 12, 13, 128, 129, 12, 13, 128, 129, 12, 13, 64,
    65, 0, 1, 64, 65, 0, 1, 64, 65, 0, 1, 64, 65, 0, 1, 0, 1, 4, 5, 0, 1, 4, 5, 0, 1, 4,
    5, 0, 1, 4, 5, 0, 1, 200, 201, 0, 1, 200, 201, 0, 1, 200, 201, 0, 1, 200, 201, 128,
    129, 12, 13, 128, 129, 12, 13, 128, 129, 12, 13, 128, 129, 12, 13, 64, 65, 0, 1, 64,
    65, 0, 1, 64, 65, 0, 1, 64, 65, 0, 1, 0, 1, 4, 5, 0, 1, 4, 5, 0, 1, 4, 5, 0, 1, 4, 5,
    0, 1, 200, 201, 0, 1, 200, 201, 0, 1, 200, 201, 0, 1, 200, 201, 128, 129, 12, 13, 128,
    129, 12, 13, 128, 129, 12, 13, 128, 129, 12, 13, 64, 65, 0, 1, 64, 65, 0, 1, 64, 65,
    0, 1, 64, 65, 0, 1]

private def squares1 : Array ℕ :=
  #[0, 1, 4, 5, 0, 1, 4, 5, 0, 1, 4, 5, 0, 1, 4, 5, 4, 5, 204, 205, 4, 5, 204, 205, 4, 5,
    204, 205, 4, 5, 204, 205, 128, 129, 12, 13, 128, 129, 12, 13, 128, 129, 12, 13, 128,
    129, 12, 13, 68, 69, 4, 5, 68, 69, 4, 5, 68, 69, 4, 5, 68, 69, 4, 5, 0, 1, 4, 5, 0, 1,
    4, 5, 0, 1, 4, 5, 0, 1, 4, 5, 4, 5, 204, 205, 4, 5, 204, 205, 4, 5, 204, 205, 4, 5,
    204, 205, 128, 129, 12, 13, 128, 129, 12, 13, 128, 129, 12, 13, 128, 129, 12, 13, 68,
    69, 4, 5, 68, 69, 4, 5, 68, 69, 4, 5, 68, 69, 4, 5, 0, 1, 4, 5, 0, 1, 4, 5, 0, 1, 4,
    5, 0, 1, 4, 5, 4, 5, 204, 205, 4, 5, 204, 205, 4, 5, 204, 205, 4, 5, 204, 205, 128,
    129, 12, 13, 128, 129, 12, 13, 128, 129, 12, 13, 128, 129, 12, 13, 68, 69, 4, 5, 68,
    69, 4, 5, 68, 69, 4, 5, 68, 69, 4, 5, 0, 1, 4, 5, 0, 1, 4, 5, 0, 1, 4, 5, 0, 1, 4, 5,
    4, 5, 204, 205, 4, 5, 204, 205, 4, 5, 204, 205, 4, 5, 204, 205, 128, 129, 12, 13, 128,
    129, 12, 13, 128, 129, 12, 13, 128, 129, 12, 13, 68, 69, 4, 5, 68, 69, 4, 5, 68, 69,
    4, 5, 68, 69, 4, 5]

private def sq (q : Bool) (w : Code) : Code :=
  Fin.ofNat 256 ((if q then squares1 else squares0).getD w.val 0)

private lemma sqfalse0 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (0 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse1 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (8 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse2 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (16 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse3 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (24 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse4 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (32 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse5 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (40 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse6 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (48 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse7 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (56 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse8 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (64 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse9 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (72 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse10 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (80 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse11 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (88 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse12 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (96 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse13 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (104 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse14 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (112 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse15 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (120 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse16 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (128 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse17 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (136 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse18 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (144 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse19 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (152 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse20 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (160 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse21 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (168 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse22 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (176 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse23 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (184 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse24 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (192 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse25 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (200 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse26 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (208 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse27 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (216 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse28 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (224 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse29 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (232 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse30 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (240 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqfalse31 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (248 + j.val)
      prod false w w = sq false w :=
  by decide +kernel

private lemma sqqfalse (w : Code) : prod false w w = sq false w := by
  have h (b : Fin 32) (a : Fin 8) :
    let x : Code := Fin.ofNat 256 (8 * b.val + a.val)
    prod false x x = sq false x := by
    fin_cases b
    · exact sqfalse0 a
    · exact sqfalse1 a
    · exact sqfalse2 a
    · exact sqfalse3 a
    · exact sqfalse4 a
    · exact sqfalse5 a
    · exact sqfalse6 a
    · exact sqfalse7 a
    · exact sqfalse8 a
    · exact sqfalse9 a
    · exact sqfalse10 a
    · exact sqfalse11 a
    · exact sqfalse12 a
    · exact sqfalse13 a
    · exact sqfalse14 a
    · exact sqfalse15 a
    · exact sqfalse16 a
    · exact sqfalse17 a
    · exact sqfalse18 a
    · exact sqfalse19 a
    · exact sqfalse20 a
    · exact sqfalse21 a
    · exact sqfalse22 a
    · exact sqfalse23 a
    · exact sqfalse24 a
    · exact sqfalse25 a
    · exact sqfalse26 a
    · exact sqfalse27 a
    · exact sqfalse28 a
    · exact sqfalse29 a
    · exact sqfalse30 a
    · exact sqfalse31 a
  have hw := w.isLt; have e := h ⟨w.val / 8, by omega⟩ ⟨w.val % 8, by omega⟩
  change prod false _ _ = sq false (Fin.ofNat 256 (8 * (w.val / 8) + w.val % 8)) at e
  rw [Nat.div_add_mod,
    show Fin.ofNat 256 w.val = w by
  apply Fin.ext; exact Nat.mod_eq_of_lt hw] at e
  exact e

private lemma sqtrue0 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (0 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue1 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (8 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue2 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (16 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue3 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (24 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue4 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (32 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue5 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (40 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue6 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (48 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue7 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (56 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue8 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (64 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue9 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (72 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue10 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (80 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue11 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (88 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue12 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (96 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue13 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (104 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue14 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (112 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue15 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (120 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue16 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (128 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue17 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (136 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue18 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (144 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue19 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (152 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue20 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (160 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue21 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (168 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue22 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (176 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue23 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (184 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue24 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (192 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue25 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (200 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue26 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (208 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue27 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (216 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue28 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (224 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue29 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (232 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue30 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (240 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqtrue31 :
    ∀ j : Fin 8,
      let w : Code := Fin.ofNat 256 (248 + j.val)
      prod true w w = sq true w :=
  by decide +kernel

private lemma sqqtrue (w : Code) : prod true w w = sq true w := by
  have h (b : Fin 32) (a : Fin 8) :
    let x : Code := Fin.ofNat 256 (8 * b.val + a.val)
    prod true x x = sq true x := by
    fin_cases b
    · exact sqtrue0 a
    · exact sqtrue1 a
    · exact sqtrue2 a
    · exact sqtrue3 a
    · exact sqtrue4 a
    · exact sqtrue5 a
    · exact sqtrue6 a
    · exact sqtrue7 a
    · exact sqtrue8 a
    · exact sqtrue9 a
    · exact sqtrue10 a
    · exact sqtrue11 a
    · exact sqtrue12 a
    · exact sqtrue13 a
    · exact sqtrue14 a
    · exact sqtrue15 a
    · exact sqtrue16 a
    · exact sqtrue17 a
    · exact sqtrue18 a
    · exact sqtrue19 a
    · exact sqtrue20 a
    · exact sqtrue21 a
    · exact sqtrue22 a
    · exact sqtrue23 a
    · exact sqtrue24 a
    · exact sqtrue25 a
    · exact sqtrue26 a
    · exact sqtrue27 a
    · exact sqtrue28 a
    · exact sqtrue29 a
    · exact sqtrue30 a
    · exact sqtrue31 a
  have hw := w.isLt; have e := h ⟨w.val / 8, by omega⟩ ⟨w.val % 8, by omega⟩
  change prod true _ _ = sq true (Fin.ofNat 256 (8 * (w.val / 8) + w.val % 8)) at e
  rw [Nat.div_add_mod,
    show Fin.ofNat 256 w.val = w by
  apply Fin.ext; exact Nat.mod_eq_of_lt hw] at e
  exact e

private lemma sqCalc (q : Bool) (w : Code) : prod q w w = sq q w := by
  cases q
  · exact sqqfalse w
  · exact sqqtrue w

private def dim : L → ℕ :=
  ![1, 3, 5, 7, 8]

private def count (q : Bool) : L → ℕ :=
  if q then ![1, 4, 4, 16, 16] else ![1, 4, 12, 32, 48]

private def n (l : L) : ℕ :=
  l.val + 1

private def zeroCodes (q : Bool) (l : L) : Finset Code :=
  (normCodes (n l)).filter fun w => cut (n l) (sq q w) = cut (n l) 0

private def oneCodes (q : Bool) (l : L) : Finset Code :=
  (normCodes (n l)).filter fun w => cut (n l) (sq q w) = cut (n l) 1

private def data (q : Bool) (l : L) : Prop :=
  (normCodes (n l)).card = 2 ^ dim l ∧
    (zeroCodes q l).card = count q l ∧
      (oneCodes q l).card = count q l ∧
        cut (n l) 0 ≠ cut (n l) 1 ∧
          ∀ w : Code, cut (n l) (sq q (sq q w)) = cut (n l) (if bit w 0 = 0 then 0 else 1)

private instance instAugmentCounts (q : Bool) (l : L) : Decidable (data q l) := by
  unfold data; infer_instance

private lemma datafalse0 : data false 0 := by decide +kernel

private lemma datafalse1 : data false 1 := by decide +kernel

private lemma datafalse2 : data false 2 := by decide +kernel

private lemma datafalse3 : data false 3 := by decide +kernel

private lemma datafalse4 : data false 4 := by decide +kernel

private lemma datatrue0 : data true 0 := by decide +kernel

private lemma datatrue1 : data true 1 := by decide +kernel

private lemma datatrue2 : data true 2 := by decide +kernel

private lemma datatrue3 : data true 3 := by decide +kernel

private lemma datatrue4 : data true 4 := by decide +kernel

private lemma counts (q : Bool) (l : L) : data q l := by
  cases q
  · fin_cases l
    · exact datafalse0
    · exact datafalse1
    · exact datafalse2
    · exact datafalse3
    · exact datafalse4
  · fin_cases l
    · exact datatrue0
    · exact datatrue1
    · exact datatrue2
    · exact datatrue3
    · exact datatrue4

private lemma qZero {G : Type*} [Group G] (f : J ≃ G) (n : ℕ) : valQ f n 0 = 0 := by
  rw [valQ, zeroVal, map_zero]

private lemma qOne {G : Type*} [Group G] (f : J ≃ G) (h : f 0 = 1) (n : ℕ) :
    valQ f n 1 = 1 := by rw [valQ, unitVal f h, map_one]

private lemma qSq {G : Type*} [Group G] (q : Bool) (f : J ≃ G)
    (hm : ∀ a b, f (gm q a b) = f a * f b) (n : ℕ) (w : Code) :
    (valQ f n w) ^ 2 = valQ f n (sq q w) := by rw [pow_two, ← mulQ q f hm, sqCalc]

private noncomputable def liftEquiv {R : Type*} [Monoid R] :
    { u : Rˣ // u ^ 2 = 1 } ≃ { x : R // x ^ 2 = 1 }
    where
  toFun u := ⟨u.val.val, by exact congrArg (fun z : Rˣ => z.val) u.property⟩
  invFun
    x :=
    ⟨⟨x.val, x.val, by simpa only [pow_two] using x.property, by
        simpa only [pow_two] using x.property⟩,
      by apply Units.ext; exact x.property⟩
  left_inv u := by apply Subtype.ext; apply Units.ext; rfl
  right_inv _ := rfl

private lemma countQuot {G : Type*} [Group G] (q : Bool) (f : J ≃ G)
    (hm : ∀ a b, f (gm q a b) = f a * f b) (h0 : f 0 = 1) (l : L) :
    let R := Q G (n l)
    Nat.card R = 2 ^ dim l ∧
      Nat.card { x : R // x ^ 2 = 0 } = count q l ∧
        Nat.card { u : Rˣ // u ^ 2 = 1 } = count q l ∧
          (∀ x : R, IsUnit x ↔ x ^ 4 = 1) ∧ (∀ u : Rˣ, u ^ 2 ≠ 1 → orderOf u = 4) := by
  classical let t := n l; let R := Q G t; let e := chartQ q f hm h0 t
  have c := counts q l
  have ne : (0 : R) ≠ 1 := by
    rw [← qZero f t, ← qOne f h0 t]
    exact fun h => c.2.2.2.1 ((cutIff q f hm h0 t 0 1).mp h)
  have : Nontrivial R := ⟨⟨0, 1, ne⟩⟩
  have hR : Nat.card R = (normCodes t).card :=
    (Nat.card_congr e).symm.trans (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])
  have sub (a : Code) :
    Nat.card { x : R // x ^ 2 = valQ f t a } =
      ((normCodes t).filter (fun w => cut t (sq q w) = cut t a)).card := by
    let eqv :=
      e.subtypeEquiv (p := fun w => cut t (sq q w.val) = cut t a) (q := fun x : R =>
        x ^ 2 = valQ f t a)
        (by
          intro w; change _ ↔ (valQ f t w.val) ^ 2 = valQ f t a
          rw [qSq q f hm, cutIff q f hm h0])
    let ss := {w ∈ normCodes t | cut t (sq q w) = cut t a}
    let d : { w : ↥(normCodes t) // cut t (sq q w.val) = cut t a } ≃ ↥ss :=
      { toFun := fun u => ⟨u.val.val, mem_filter.mpr ⟨u.val.property, u.property⟩⟩,
        invFun := fun u =>
          ⟨⟨u.val, (mem_filter.mp u.property).1⟩, (mem_filter.mp u.property).2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact
      (Nat.card_congr eqv).symm.trans
        ((Nat.card_congr d).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_coe]))
  have zeros := sub 0; rw [qZero] at zeros; have ones := sub 1; rw [qOne f h0] at ones
  have power (w : Code) : (valQ f t w) ^ 4 = (if bit w 0 = 0 then 0 else 1) := by
    rw [show (4 : ℕ) = 2 * 2 by
    decide, pow_mul, qSq q f hm, qSq q f hm]
    by_cases h : bit w 0 = 0
    · rw [ite_eq_left h, ← qZero f t, cutIff q f hm h0]
      simpa only [ite_eq_left h] using c.2.2.2.2 w
    · rw [ite_eq_right h, ← qOne f h0 t, cutIff q f hm h0]
      simpa only [ite_eq_right h] using c.2.2.2.2 w
  have units (x : R) : IsUnit x ↔ x ^ 4 = 1 := by
    constructor
    · intro u; obtain ⟨w, rfl⟩ := e.surjective x; change (valQ f t w.val) ^ 4 = 1
      rw [power]; split_ifs with h
      · have z : (valQ f t w.val) ^ 4 = 0 := by rw [power, ite_eq_left h]
        exact False.elim ((u.pow 4).ne_zero z)
      · rfl
    · intro h; exact ⟨⟨x, x ^ 3, by rw [← pow_succ', h], by rw [← pow_succ, h]⟩, rfl⟩
  refine
    ⟨hR.trans c.1, zeros.trans c.2.1,
      (Nat.card_congr liftEquiv).trans (ones.trans c.2.2.1), units, ?_⟩
  intro u z
  have eq : u ^ 4 = 1 := by apply Units.ext; exact (units u.val).mp u.isUnit
  have hd := orderOf_dvd_of_pow_eq_one eq; have lo := Nat.le_of_dvd (by decide : 0 < 4) hd
  have hn : ¬(orderOf u ∣ 2) := fun h => z (orderOf_dvd_iff_pow_eq_one.mp h)
  exact
    (by decide +kernel : ∀ d : Fin 5, d.val ∣ 4 → ¬(d.val ∣ 2) → d.val = 4)
      ⟨orderOf u, by omega⟩ hd hn

private lemma fifth {G : Type*} [Group G] (q : Bool) (f : J ≃ G)
    (hm : ∀ a b, f (gm q a b) = f a * f b) (h0 : f 0 = 1) :
    (RingHom.ker (aug G)) ^ 5 = ⊥ := by
  apply le_antisymm _ bot_le; intro x hx; obtain ⟨w, rfl⟩ := (equivB f).surjective x
  have e := (powerIff q f hm h0 5 w).mp hx
  have hw : bit w = bit 0 := by
    funext i
    rw [e i ((by decide +kernel : ∀ j : J, degree j < 5) i)]
    exact (by decide +kernel : ∀ j : J, 0 = bit 0 j) i
  have u : w = 0 := (encodeBit w).symm.trans ((congrArg encode hw).trans (encodeBit 0))
  rw [u, zeroVal]; exact Ideal.zero_mem _

private lemma early (n : ℕ) (hn : n ≤ 2) (a b : Code) :
    cut n (prod false a b) = cut n (prod true a b) := by
  unfold cut; apply congrArg encode; funext k; by_cases h : degree k < n
  · simp only [ite_eq_left h, prod, bitEncode]; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    rw [(by decide +kernel :
          ∀ i j k : J, degree k < 2 → bit (table false i j) k = bit (table true i j) k)
        i j k (by omega)]
  · simp only [ite_eq_right h]

private noncomputable def lowEquiv {G H : Type*} [Group G] [Group H] (f : J ≃ G)
    (g : J ≃ H) (hf : ∀ a b, f (gm false a b) = f a * f b)
    (hg : ∀ a b, g (gm true a b) = g a * g b) (f0 : f 0 = 1) (g0 : g 0 = 1) (n : ℕ)
    (hn : n ≤ 2) : Q G n ≃+* Q H n := by
  let e := chartQ false f hf f0 n; let d := chartQ true g hg g0 n; let m := e.symm.trans d
  have action (w : Code) : m (valQ f n w) = valQ g n w := by
    let x : ↥(normCodes n) := ⟨cut n w, mem_filter.mpr ⟨mem_univ _, cutId n w⟩⟩
    have ex : e x = valQ f n w := (cutIff false f hf f0 n ..).mpr (cutId n w); rw [← ex]
    change d (e.symm (e x)) = _; rw [e.symm_apply_apply]
    exact (cutIff true g hg g0 n ..).mpr (cutId n w)
  have sur : Function.Surjective (valQ f n) := fun y => by
    obtain ⟨z, h⟩ := e.surjective y; exact ⟨z.val, h⟩
  have add (x y : Q G n) : m (x + y) = m x + m y := by
    obtain ⟨a, rfl⟩ := sur x; obtain ⟨b, rfl⟩ := sur y
    exact
      (congrArg m (addQ f n a b).symm).trans
        ((action _).trans
          ((addQ g n a b).trans (congrArg₂ (· + ·) (action a).symm (action b).symm)))
  have mul (x y : Q G n) : m (x * y) = m x * m y := by
    obtain ⟨a, rfl⟩ := sur x; obtain ⟨b, rfl⟩ := sur y
    have eq : valQ g n (prod false a b) = valQ g n (prod true a b) :=
      (cutIff true g hg g0 n ..).mpr (early n hn ..)
    exact
      (congrArg m (mulQ false f hf n a b).symm).trans
        ((action _).trans
          (eq.trans
            ((mulQ true g hg n a b).trans
              (congrArg₂ (· * ·) (action a).symm (action b).symm))))
  exact { m with map_add' := add, map_mul' := mul }

private abbrev GD :=
  DihedralGroup 4

private abbrev GQ :=
  QuaternionGroup 2

private def encD : J → GD :=
  ![.r 0, .r 1, .r 2, .r 3, .sr 0, .sr 3, .sr 2, .sr 1]

private def encQ : J → GQ :=
  ![.a 0, .a 1, .a 2, .a 3, .xa 0, .xa 3, .xa 2, .xa 1]

private def decD : GD → J
  | .r i => Fin.ofNat 8 i.val
  | .sr i => Fin.ofNat 8 (4 + (-i).val)

private def decQ : GQ → J
  | .a i => Fin.ofNat 8 i.val
  | .xa i => Fin.ofNat 8 (4 + (-i).val)

private def dmap : J ≃ GD :=
  ⟨encD, decD, by decide +kernel, by
    intro g
    cases g with
    | r i => fin_cases i <;> rfl
    | sr i => fin_cases i <;> rfl⟩

private def qmap : J ≃ GQ :=
  ⟨encQ, decQ, by decide +kernel, by
    intro g
    cases g with
    | a i => fin_cases i <;> rfl
    | xa i => fin_cases i <;> rfl⟩

private lemma dMul : ∀ i j : J, dmap (gm false i j) = dmap i * dmap j := by decide +kernel

private lemma qMul : ∀ i j : J, qmap (gm true i j) = qmap i * qmap j := by decide +kernel

private lemma dOne : dmap 0 = 1 :=
  rfl

private lemma quaternionOne : qmap 0 = 1 :=
  rfl

private lemma rankOf {G : Type*} [Group G] (q : Bool) (f : J ≃ G)
    (hm : ∀ a b, f (gm q a b) = f a * f b) (h0 : f 0 = 1) (l : L) :
    Module.finrank K (Q G (n l)) = dim l := by
  let e := chartQ q f hm h0 (n l)
  let : Fintype (Q G (n l)) := Fintype.ofEquiv _ e
  have h : Nat.card (Q G (n l)) = 2 ^ (Module.finrank K (Q G (n l))) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K), ZMod.card]
  exact
    Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
      (h.symm.trans (countQuot q f hm h0 l).1)

private lemma apart : ¬Nonempty ((Q GD 3)ˣ ≃* (Q GQ 3)ˣ) := by
  rintro ⟨e⟩
  let f :=
    e.toEquiv.subtypeEquiv (p := fun u : (Q GD 3)ˣ => u ^ 2 = 1) (q :=
      fun u : (Q GQ 3)ˣ => u ^ 2 = 1)
      (by
        intro u; change u ^ 2 = 1 ↔ (e u) ^ 2 = 1
        rw [← map_pow, ← map_one e, e.injective.eq_iff])
  have h := Nat.card_congr f
  have d : Nat.card { u : (Q GD 3)ˣ // u ^ 2 = 1 } = 12 :=
    (countQuot false dmap dMul dOne 2).2.2.1
  have q : Nat.card { u : (Q GQ 3)ˣ // u ^ 2 = 1 } = 4 :=
    (countQuot true qmap qMul quaternionOne 2).2.2.1
  exact (by decide : (12 : ℕ) ≠ 4) (d.symm.trans (h.trans q))

/-- **The first augmentation quotient separating dihedral and quaternion units.**
Let $G$ be the dihedral or quaternion group of order eight, and $I$ the augmentation
ideal of $\mathbf F_2[G]$. For $n=1,2,3,4,5$ the quotients by $I^n$ have dimensions
$1,3,5,7,8$ in both cases; $I^5=0$. For $n=1,2$ the two quotient rings are
isomorphic. For $n=3$ even their groups of units are not isomorphic.

For increasing $n$ the dihedral quotients have $1,4,12,32,48$ elements whose square
is zero; the quaternion quotients have $1,4,4,16,16$. Such elements belong to the
augmentation ideal of the quotient. Adding one gives the units of square one,
including the identity, and every other unit has order four. The difference in
multiplication is not visible in the dimensions alone.

Source: Richard Hain,
[Lectures on the Hodge-de Rham Theory of the Fundamental Group of the Thrice-Punctured Projective Line](https://swc-math.github.io/aws/2005/05HainNotes.pdf#page=10),
notes dated 10 March 2005, §1.5, pp. 10–12. The augmentation filtration is from the lecture. The
two finite group algebras, their unit counts and the first distinction are derived here. -/
public theorem
  first_augmentation_quotients_separating_dihedral_and_quaternion_unit_groups :
    let F := ZMod 2
    let D := DihedralGroup 4
    let H := QuaternionGroup 2
    let I := RingHom.ker (MonoidAlgebra.lift F F D (1 : D →* F)).toRingHom
    let J := RingHom.ker (MonoidAlgebra.lift F F H (1 : H →* F)).toRingHom
    let R (n : ℕ) := MonoidAlgebra F D ⧸ I ^ n
    let S (n : ℕ) := MonoidAlgebra F H ⧸ J ^ n
    I ^ 5 = ⊥ ∧
      J ^ 5 = ⊥ ∧
        (∀ n : ℕ, 1 ≤ n → n ≤ 2 → Nonempty (R n ≃+* S n)) ∧
          ¬Nonempty ((R 3)ˣ ≃* (S 3)ˣ) ∧
            ∀ i : Fin 5,
              let n := i.val + 1
              let dim := (![1, 3, 5, 7, 8] : Fin 5 → ℕ) i
              let d := (![1, 4, 12, 32, 48] : Fin 5 → ℕ) i
              let h := (![1, 4, 4, 16, 16] : Fin 5 → ℕ) i
              Module.finrank F (R n) = dim ∧
                Module.finrank F (S n) = dim ∧
                  Nat.card { x : R n // x ^ 2 = 0 } = d ∧
                    Nat.card { x : S n // x ^ 2 = 0 } = h ∧
                      Nat.card { u : (R n)ˣ // u ^ 2 = 1 } = d ∧
                        Nat.card { u : (S n)ˣ // u ^ 2 = 1 } = h ∧
                          (∀ x : R n, IsUnit x ↔ x ^ 4 = 1) ∧
                            (∀ x : S n, IsUnit x ↔ x ^ 4 = 1) ∧
                              (∀ u : (R n)ˣ, u ^ 2 ≠ 1 → orderOf u = 4) ∧
                                ∀ u : (S n)ˣ, u ^ 2 ≠ 1 → orderOf u = 4 := by
  intro F D H I J R S
  refine
    ⟨fifth false dmap dMul dOne, fifth true qmap qMul quaternionOne, fun n _ hn =>
      ⟨lowEquiv dmap qmap dMul qMul dOne quaternionOne n hn⟩, apart, ?_⟩
  intro i; have d := countQuot false dmap dMul dOne i
  have h := countQuot true qmap qMul quaternionOne i
  exact
    ⟨rankOf false dmap dMul dOne i, rankOf true qmap qMul quaternionOne i, d.2.1, h.2.1,
      d.2.2.1, h.2.2.1, d.2.2.2.1, h.2.2.2.1, d.2.2.2.2, h.2.2.2.2⟩


end AugmentationUnitOrders
