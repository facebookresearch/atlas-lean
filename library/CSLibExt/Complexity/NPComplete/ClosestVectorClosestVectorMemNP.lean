/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ClosestVectorDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# CLOSEST VECTOR PROBLEM belongs to NP

The certificate for `MetaMathlibExt.Complexity.NPComplete.ClosestVector.closestVector_mem_NP`
uses an integer coefficient vector and a scaled right inverse of the basis matrix. The verifier
checks the input shape, the inverse and lattice-vector identities, and the squared distance.
An adjugate bound controls the certificate length in the binary input size.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ClosestVector

open BitstringEncoding Computability
open Cslib.Complexity (IsPolyTime)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open scoped BigOperators

private abbrev Word := List Bool
private abbrev IntegerCode := ℕ × ℕ

private def code (z : ℤ) : IntegerCode := (z.toNat, (-z).toNat)

@[simp] private theorem intOf_code (z : ℤ) : intOf (code z) = z := by
  unfold code intOf
  omega

private theorem abs_intOf_lt {p : IntegerCode} {m : ℕ}
    (h₁ : p.1 < 2 ^ m) (h₂ : p.2 < 2 ^ m) :
    |intOf p| < (2 : ℤ) ^ m := by
  have h₁' : (p.1 : ℤ) < (2 : ℤ) ^ m := by exact_mod_cast h₁
  have h₂' : (p.2 : ℤ) < (2 : ℤ) ^ m := by exact_mod_cast h₂
  rw [abs_lt]
  unfold intOf
  omega

private theorem nat_lt_of_decode {s : Word} {a : ℕ} (h : bitDecode s = some a) :
    a < 2 ^ (s.length + 1) := by
  change some (decodeNat s) = some a at h
  have hs := Cslib.Complexity.FramedCNF.length_normalizeNat_le s
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat] at hs
  rw [Option.some.inj h] at hs
  exact Nat.size_le.mp hs

private theorem decode_member {α : Type} [BitstringEncoding α] {s : Word}
    {l : List α} (h : bitDecode s = some l) {a : α} (ha : a ∈ l) :
    ∃ t : Word, bitDecode t = some a ∧ t.length ≤ s.length := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  have hd : decodeNat (encodeNat j) < l.length := by simpa using hj
  refine ⟨frameAt (encodeNat j) s, ?_, ?_⟩
  · simpa using frameAt_decode h hd
  · unfold frameAt
    split
    next bs hb =>
      rw [blocks_decode_sound hb]
      have ht : (bs.getD (decodeNat (encodeNat j)) []).length ≤
          (bs.map delimit).flatten.length := by
        by_cases hj' : decodeNat (encodeNat j) < bs.length
        · rw [List.getD_eq_getElem _ _ hj']
          have hm := List.getElem_mem (l := bs) hj'
          have hm' := List.mem_map_of_mem (f := fun b : Word => (delimit b).length) hm
          have hh := List.le_sum_of_mem hm'
          rw [List.length_flatten, List.map_map]
          change _ ≤ (bs.map (fun b => (delimit b).length)).sum
          refine le_trans (b := (delimit (bs[decodeNat (encodeNat j)])).length) ?_ hh
          rw [length_delimit]
          omega
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj')]
          exact Nat.zero_le _
      exact ht
    next => simp

private theorem pair_bound {s : Word} {p : IntegerCode} (h : bitDecode s = some p) :
    |intOf p| < (2 : ℤ) ^ (s.length + 1) := by
  obtain ⟨t, u, rfl, ht, hu⟩ := decoded_pair_parts h
  have h₁ := nat_lt_of_decode ht
  have h₂ := nat_lt_of_decode hu
  apply abs_intOf_lt
  · exact h₁.trans_le (Nat.pow_le_pow_right (by decide) (by
      simp only [List.length_append, length_delimit]; omega))
  · exact h₂.trans_le (Nat.pow_le_pow_right (by decide) (by
      simp only [List.length_append, length_delimit]; omega))

private theorem det_bound {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hn : n ≤ 2 ^ m) (hA : ∀ a b, |A a b| ≤ (2 : ℤ) ^ m) :
    |A.det| ≤ (2 : ℤ) ^ (2 * m * n) := by
  calc
    |A.det| ≤ ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℤ) * ∏ j, A (σ j) j| := by
      rw [Matrix.det_apply']
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (2 : ℤ) ^ (m * n) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, Finset.abs_prod, Equiv.Perm.sign_abs, one_mul, pow_mul]
      have hp := Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ => (2 : ℤ) ^ m)
        (fun j _ => abs_nonneg (A (σ j) j)) (fun j _ => hA _ _)
      simpa using hp
    _ ≤ (2 : ℤ) ^ (2 * m * n) := by
      have hf : n.factorial ≤ (2 ^ m) ^ n :=
        (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left hn _)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        two_mul, add_mul, pow_add]
      have h : (n.factorial : ℤ) ≤ (2 : ℤ) ^ (m * n) := by
        rw [pow_mul]
        exact_mod_cast hf
      exact mul_le_mul_of_nonneg_right h (by positivity)

private theorem adjugate_bound {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hn : n ≤ 2 ^ m) (hA : ∀ a b, |A a b| ≤ (2 : ℤ) ^ m) (i j : Fin n) :
    |A.adjugate i j| ≤ (2 : ℤ) ^ (2 * m * n) := by
  rw [Matrix.adjugate_apply]
  apply det_bound _ hn
  intro a b
  by_cases h : a = j
  · subst a
    simp only [Matrix.updateRow_self, Pi.single_apply]
    split
    · rw [abs_one]
      exact one_le_pow₀ (by decide)
    · rw [abs_zero]
      positivity
  · rw [Matrix.updateRow_ne h]
    exact hA _ _

private theorem det_ne_zero_of_scaled_right_inverse {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℤ} {d : ℤ}
    (h : A * B = d • (1 : Matrix (Fin n) (Fin n) ℤ)) (hd : d ≠ 0) : A.det ≠ 0 := by
  intro hz
  have he := congrArg Matrix.det h
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at he
  exact (pow_ne_zero _ hd) he.symm

private theorem abs_vecMul_bound {n a b c : ℕ} {u : Fin n → ℤ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hn : n ≤ 2 ^ c)
    (hu : ∀ j, |u j| ≤ (2 : ℤ) ^ a) (hA : ∀ i j, |A i j| ≤ (2 : ℤ) ^ b)
    (j : Fin n) : |Matrix.vecMul u A j| ≤ (2 : ℤ) ^ (c + (a + b)) := by
  rw [Matrix.vecMul, dotProduct]
  calc
    |∑ i, u i * A i j| ≤ ∑ i, |u i * A i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (2 : ℤ) ^ (a + b) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, pow_add]
      exact mul_le_mul (hu i) (hA i j) (abs_nonneg _) (by positivity)
    _ ≤ (2 : ℤ) ^ (c + (a + b)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn' : (n : ℤ) ≤ (2 : ℤ) ^ c := by exact_mod_cast hn
      simpa only [pow_add] using mul_le_mul_of_nonneg_right hn'
        (pow_nonneg (by decide : (0 : ℤ) ≤ 2) (a + b))

private theorem lattice_point_bound (i : ClosestVectorInstance) (x : Fin (dim i) → ℤ) (m : ℕ)
    (hb : ∀ j, |target i j| ≤ (2 : ℤ) ^ m) (hK : (i.2.2 : ℤ) ≤ (2 : ℤ) ^ m)
    (hx : ∑ j, (Matrix.vecMul x (basisMatrix i) j - target i j) ^ 2 ≤ (i.2.2 : ℤ) ^ 2)
    (j : Fin (dim i)) : |Matrix.vecMul x (basisMatrix i) j| ≤ (2 : ℤ) ^ (m + 1) := by
  have hj := (Finset.single_le_sum (f := fun t =>
    (Matrix.vecMul x (basisMatrix i) t - target i t) ^ 2)
    (fun t _ => sq_nonneg _) (Finset.mem_univ j)).trans hx
  have hdist : |Matrix.vecMul x (basisMatrix i) j - target i j| ≤ (i.2.2 : ℤ) := by
    rw [abs_le]
    constructor <;> by_contra! h <;> nlinarith
  have htri := abs_add_le (Matrix.vecMul x (basisMatrix i) j - target i j) (target i j)
  rw [sub_add_cancel] at htri
  rw [pow_succ]
  linarith [hb j]

private theorem coefficient_bound {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {x : Fin n → ℤ} (hn : n ≤ 2 ^ m) (hA : ∀ i j, |A i j| ≤ (2 : ℤ) ^ m)
    (hd : A.det ≠ 0) (hv : ∀ j, |Matrix.vecMul x A j| ≤ (2 : ℤ) ^ (m + 1))
    (j : Fin n) : |x j| ≤ (2 : ℤ) ^ (m + (m + 1 + 2 * m * n)) := by
  have he := abs_vecMul_bound hn hv (adjugate_bound A hn hA) j
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at he
  change |A.det * x j| ≤ _ at he
  rw [abs_mul] at he
  have hd' : 1 ≤ |A.det| := by
    have := abs_pos.mpr hd
    omega
  calc
    |x j| = 1 * |x j| := (one_mul _).symm
    _ ≤ |A.det| * |x j| := mul_le_mul_of_nonneg_right hd' (abs_nonneg _)
    _ ≤ _ := he

/-! ### Polynomial-time operations on the encoded fields -/

private def pair (a b : Word) : Word := delimit a ++ b

@[simp] private theorem first_pair (a b : Word) : firstFrame (pair a b) = a :=
  firstFrame_delimit _ _

@[simp] private theorem after_pair (a b : Word) : afterFrame (pair a b) = b :=
  afterFrame_delimit _ _

private def signed (s : Word) : ℤ :=
  (decodeNat (firstFrame s) : ℤ) - (decodeNat (afterFrame s) : ℤ)

@[simp] private theorem signed_code (z : ℤ) : signed (bitEncode (code z)) = z := by
  change signed (pair (encodeNat (code z).1) (encodeNat (code z).2)) = z
  simpa [signed, intOf] using intOf_code z

private theorem signed_of_decode {s : Word} {z : IntegerCode} (h : bitDecode s = some z) :
    signed s = intOf z := by
  have hs := decode_pair_fields h
  change some (decodeNat (firstFrame s)) = some z.1 ∧
    some (decodeNat (afterFrame s)) = some z.2 at hs
  simp [signed, intOf, Option.some.inj hs.1, Option.some.inj hs.2]

private abbrev Field := {f : Word → Word // IsPolyTime f}
private abbrev Test := {f : Word → Bool // IsPolyTime f}

private def whole : Field := ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩⟩

private def const (s : Word) : Field := ⟨fun _ => s, polyConst s⟩

private def into (f g : Field) : Field := ⟨f.1 ∘ g.1, g.2.comp f.2⟩

private def first (f : Field) : Field := into ⟨firstFrame, polyFirstFrame⟩ f

private def rest (f : Field) : Field := into ⟨afterFrame, polyAfterFrame⟩ f

private def pack (f g : Field) : Field := ⟨fun s => pair (f.1 s) (g.1 s), polyPack f.2 g.2⟩

private def pick (xs j : Field) : Field :=
  ⟨fun s => frameAt (j.1 s) (xs.1 s), polyFrameAt j.2 xs.2⟩

private def count (d xs : Field) : Test :=
  ⟨fun s => frameCountEq (d.1 s) (xs.1 s), polyFrameCountEq d.2 xs.2⟩

private def nat (n : ℕ) : Field := const (encodeNat n)

private def plus (a b : Field) : Field :=
  ⟨fun s => encodeNat (decodeNat (a.1 s) + decodeNat (b.1 s)), polyEncodeAdd a.2 b.2⟩

private def times (a b : Field) : Field :=
  ⟨fun s => encodeNat (decodeNat (a.1 s) * decodeNat (b.1 s)), polyEncodeMul a.2 b.2⟩

private def eqNat (a b : Field) : Test :=
  ⟨fun s => decide (decodeNat (a.1 s) = decodeNat (b.1 s)), polyNatEq a.2 b.2⟩

private def ltNat (a b : Field) : Test :=
  ⟨fun s => decide (decodeNat (a.1 s) < decodeNat (b.1 s)), polyNatLt a.2 b.2⟩

private def both (a b : Test) : Test :=
  ⟨fun s => a.1 s && b.1 s, MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and a.2 b.2⟩

private def neg (a : Test) : Test := ⟨fun s => !a.1 s, polyNotB a.2⟩

private def implies (a b : Test) : Test := neg (both a (neg b))

private def choose (c : Test) (a b : Field) : Field :=
  ⟨fun s => if c.1 s then a.1 s else b.1 s, polyIte c.2 a.2 b.2⟩

private def every (xs : Field) (p : (Field → Field) → Field → Test) : Test :=
  let t := p (fun f => into f (first whole)) (rest whole)
  ⟨fun s => allF (fun c j => t.1 (pair c j)) s (xs.1 s), polyAllF (P :=
    fun c j => t.1 (pair c j)) ((polyPack polyFirstFrame polyAfterFrame).comp t.2) whole.2 xs.2⟩

private def sumNat (a : Field) : Field :=
  first (into ⟨Partition.reduceToSubsetSum,
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum⟩ a)

private def subZ (a b : Field) : Field :=
  pack (plus (first a) (rest b)) (plus (rest a) (first b))

private def mulZ (a b : Field) : Field :=
  pack (plus (times (first a) (first b)) (times (rest a) (rest b)))
    (plus (times (first a) (rest b)) (times (rest a) (first b)))

private def eqZ (a b : Field) : Test :=
  eqNat (plus (first a) (rest b)) (plus (rest a) (first b))

private def leZ (a b : Field) : Test :=
  neg (ltNat (plus (rest a) (first b)) (plus (first a) (rest b)))

private def zconst (a : ℤ) : Field := const (bitEncode (code a))

@[simp] private theorem whole_eval (s : Word) : whole.1 s = s := rfl
@[simp] private theorem const_eval (a s : Word) : (const a).1 s = a := rfl
@[simp] private theorem into_eval (f g : Field) (s : Word) :
    (into f g).1 s = f.1 (g.1 s) := rfl
@[simp] private theorem first_eval (a : Field) (s : Word) :
    (first a).1 s = firstFrame (a.1 s) := rfl
@[simp] private theorem rest_eval (a : Field) (s : Word) :
    (rest a).1 s = afterFrame (a.1 s) := rfl
@[simp] private theorem pack_eval (a b : Field) (s : Word) :
    (pack a b).1 s = pair (a.1 s) (b.1 s) := rfl
@[simp] private theorem pick_eval (a j : Field) (s : Word) :
    (pick a j).1 s = frameAt (j.1 s) (a.1 s) := rfl
@[simp] private theorem count_eval (d a : Field) (s : Word) :
    (count d a).1 s = frameCountEq (d.1 s) (a.1 s) := rfl
@[simp] private theorem nat_eval (n : ℕ) (s : Word) : (nat n).1 s = encodeNat n := rfl
@[simp] private theorem plus_eval (a b : Field) (s : Word) :
    decodeNat ((plus a b).1 s) = decodeNat (a.1 s) + decodeNat (b.1 s) := decode_encodeNat _
@[simp] private theorem times_eval (a b : Field) (s : Word) :
    decodeNat ((times a b).1 s) = decodeNat (a.1 s) * decodeNat (b.1 s) := decode_encodeNat _
@[simp] private theorem eqNat_eval (a b : Field) (s : Word) :
    (eqNat a b).1 s = true ↔ decodeNat (a.1 s) = decodeNat (b.1 s) := by
  simp [eqNat]
@[simp] private theorem ltNat_eval (a b : Field) (s : Word) :
    (ltNat a b).1 s = true ↔ decodeNat (a.1 s) < decodeNat (b.1 s) := by
  simp [ltNat]
@[simp] private theorem both_eval (a b : Test) (s : Word) :
    (both a b).1 s = true ↔ a.1 s = true ∧ b.1 s = true := Bool.and_eq_true_iff
@[simp] private theorem neg_eval (a : Test) (s : Word) :
    (neg a).1 s = true ↔ ¬a.1 s = true := by
  change (!a.1 s) = true ↔ ¬a.1 s = true
  cases a.1 s <;> decide
@[simp] private theorem implies_eval (a b : Test) (s : Word) :
    (implies a b).1 s = true ↔ (a.1 s = true → b.1 s = true) := by
  simp [implies]
@[simp] private theorem choose_eval (c : Test) (a b : Field) (s : Word) :
    (choose c a b).1 s = if c.1 s then a.1 s else b.1 s := rfl
@[simp] private theorem zconst_eval (a : ℤ) (s : Word) :
    (zconst a).1 s = bitEncode (code a) := rfl

private theorem every_eval {xs : Field} {s : Word} {bs : List Word}
    (h : undelimitBlocks (xs.1 s) = some bs) (p : (Field → Field) → Field → Test) :
    (every xs p).1 s = true ↔
      ∀ j ∈ bs, (p (fun f => into f (first whole)) (rest whole)).1 (pair s j) = true := by
  simp [every, allF, h, List.all_eq_true]

private theorem count_eval_of_frames {d xs : Word} {bs : List Word}
    (h : undelimitBlocks xs = some bs) :
    frameCountEq d xs = true ↔ bs.length = decodeNat d := by
  simp [frameCountEq, h]

private theorem frames_of_count {d xs : Word} (h : frameCountEq d xs = true) :
    ∃ bs, undelimitBlocks xs = some bs ∧ bs.length = decodeNat d := by
  cases hd : undelimitBlocks xs with
  | none => simp [frameCountEq, hd] at h
  | some bs => exact ⟨bs, rfl, (count_eval_of_frames hd).mp h⟩

private theorem sumNat_eval {a : Field} {s : Word} {ns : List ℕ}
    (h : bitDecode (a.1 s) = some ns) :
    decodeNat ((sumNat a).1 s) = ns.sum := by
  change decodeNat (firstFrame (Partition.reduceToSubsetSum (a.1 s))) = _
  simp [Partition.reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS]

@[simp] private theorem subZ_eval (a b : Field) (s : Word) :
    signed ((subZ a b).1 s) = signed (a.1 s) - signed (b.1 s) := by
  simp [subZ, signed]
  ring

@[simp] private theorem mulZ_eval (a b : Field) (s : Word) :
    signed ((mulZ a b).1 s) = signed (a.1 s) * signed (b.1 s) := by
  simp [mulZ, signed]
  ring

@[simp] private theorem eqZ_eval (a b : Field) (s : Word) :
    (eqZ a b).1 s = true ↔ signed (a.1 s) = signed (b.1 s) := by
  simp only [eqZ, eqNat_eval, plus_eval, first_eval, rest_eval, signed]
  omega

@[simp] private theorem leZ_eval (a b : Field) (s : Word) :
    (leZ a b).1 s = true ↔ signed (a.1 s) ≤ signed (b.1 s) := by
  simp only [leZ, neg_eval, ltNat_eval, plus_eval, first_eval, rest_eval, signed]
  omega

private def listWord (bs : List Word) : Word := (bs.map delimit).flatten

private def table {n : ℕ} (f : Fin n → Word) : Word := listWord (List.ofFn f)

@[simp] private theorem frames_listWord (bs : List Word) :
    undelimitBlocks (listWord bs) = some bs := undelimitBlocks_flatten_delimit bs

@[simp] private theorem frames_table {n : ℕ} (f : Fin n → Word) :
    undelimitBlocks (table f) = some (List.ofFn f) := frames_listWord _

private theorem frameAt_frames {j xs : Word} {bs : List Word}
    (h : undelimitBlocks xs = some bs) :
    frameAt j xs = bs.getD (decodeNat j) [] := by
  simp [frameAt, h]

private theorem frameAt_table {n : ℕ} (j : Word) (f : Fin n → Word) (h : decodeNat j < n) :
    frameAt j (table f) = f ⟨decodeNat j, h⟩ := by
  rw [frameAt_frames (frames_table f)]
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

/-! ### Checking an index list and a signed sum -/

private def rangeCheck (d r : Field) : Test :=
  both (count d r) (both (eqNat (pick r (nat 0)) (nat 0))
    (every r fun up j =>
      let k := plus j (nat 1)
      implies (ltNat k (up d)) (eqNat (pick (up r) k) k)))

private theorem rangeCheck_iff (d r : Field) (s : Word) :
    (rangeCheck d r).1 s = true ↔
      ∃ bs, undelimitBlocks (r.1 s) = some bs ∧
        bs.map decodeNat = List.range (decodeNat (d.1 s)) := by
  cases hr : undelimitBlocks (r.1 s) with
  | none => simp [rangeCheck, frameCountEq, hr]
  | some bs =>
    simp only [rangeCheck, both_eval, count_eval, count_eval_of_frames hr, eqNat_eval, pick_eval,
      nat_eval, every_eval hr, implies_eval, ltNat_eval, plus_eval, into_eval,
      first_eval, rest_eval, whole_eval, first_pair, after_pair, decode_encodeNat,
      frameAt_frames hr, Option.some.injEq, exists_eq_left']
    let n := decodeNat (d.1 s)
    change (bs.length = n ∧ decodeNat (bs.getD 0 []) = 0 ∧
      (∀ j ∈ bs, decodeNat j + 1 < n →
        decodeNat (bs.getD (decodeNat j + 1) []) = decodeNat j + 1)) ↔ _
    constructor
    · rintro ⟨hl, hz, hs⟩
      have hpos : ∀ j, j < n → decodeNat (bs.getD j []) = j := by
        intro j
        induction j with
        | zero => exact fun _ => hz
        | succ j ih =>
          intro hj
          have hlt : j < bs.length := by omega
          have hm : bs.getD j [] ∈ bs := by
            rw [List.getD_eq_getElem _ _ hlt]
            exact List.getElem_mem hlt
          have h := hs _ hm
          rw [ih (by omega)] at h
          exact h hj
      apply List.ext_getElem (by simp [hl, n])
      intro j hj hk
      have hlt : j < bs.length := by simpa using hj
      simp only [List.getElem_map, List.getElem_range]
      have hj' := hpos j (by omega)
      rw [List.getD_eq_getElem _ _ hlt] at hj'
      exact hj'
    · intro he
      have hl : bs.length = n := by simpa using congrArg List.length he
      have hp (j : ℕ) (hj : j < n) : decodeNat (bs.getD j []) = j := by
        have hlt : j < bs.length := by omega
        have h := congrArg (fun l : List ℕ => l.getD j 0) he
        rw [List.getD_eq_getElem _ _ (by simpa using hlt),
          List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
          List.getElem_range] at h
        rw [List.getD_eq_getElem _ _ hlt]
        exact h
      refine ⟨hl, ?_, fun j _ hj => hp _ hj⟩
      by_cases hn : 0 < n
      · exact hp 0 hn
      · have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [this]
        rfl

private theorem index_lt {n : ℕ} {bs : List Word} (hr : bs.map decodeNat = List.range n)
    {j : Word} (hj : j ∈ bs) : decodeNat j < n :=
  List.mem_range.mp (hr ▸ List.mem_map_of_mem hj)

private theorem index_exists {n : ℕ} {bs : List Word} (hr : bs.map decodeNat = List.range n)
    (j : Fin n) : ∃ b ∈ bs, decodeNat b = j := by
  have h := List.mem_range.mpr j.isLt
  rw [← hr] at h
  exact List.mem_map.mp h

private def sumZ (t : Field) : Field := pack (sumNat (first t)) (sumNat (rest t))

private def sumCheck (d r t : Field) (term : (Field → Field) → Field → Field) : Test :=
  both (count d (first t)) (both (count d (rest t))
    (every r fun up j =>
      eqZ (pack (pick (first (up t)) j) (pick (rest (up t)) j)) (term up j)))

private def termTable {n : ℕ} (f : Fin n → ℤ) : Word :=
  pair (table fun j => encodeNat (code (f j)).1) (table fun j => encodeNat (code (f j)).2)

private theorem sumZ_frames {s : Word} {t : Field} {xs ys : List Word}
    (hx : undelimitBlocks (firstFrame (t.1 s)) = some xs)
    (hy : undelimitBlocks (afterFrame (t.1 s)) = some ys) :
    signed ((sumZ t).1 s) = ((xs.map decodeNat).sum : ℤ) - ((ys.map decodeNat).sum : ℤ) := by
  have hx' : bitDecode ((first t).1 s) = some (xs.map decodeNat) := by
    rw [first_eval, decode_list_nat, hx]
    rfl
  have hy' : bitDecode ((rest t).1 s) = some (ys.map decodeNat) := by
    rw [rest_eval, decode_list_nat, hy]
    rfl
  simp only [sumZ, signed, pack_eval, first_pair, after_pair, sumNat_eval hx', sumNat_eval hy']

private theorem sumCheck_sound {d r t : Field} {s : Word} {n : ℕ} {bs : List Word}
    {term : (Field → Field) → Field → Field} {f : Fin n → ℤ}
    (hd : decodeNat (d.1 s) = n) (hb : undelimitBlocks (r.1 s) = some bs)
    (hr : bs.map decodeNat = List.range n)
    (hf : ∀ b (h : b ∈ bs),
      signed ((term (fun g => into g (first whole)) (rest whole)).1 (pair s b)) =
        f ⟨decodeNat b, index_lt hr h⟩)
    (h : (sumCheck d r t term).1 s = true) :
    signed ((sumZ t).1 s) = ∑ j, f j := by
  simp only [sumCheck, both_eval, count_eval, first_eval, rest_eval, every_eval hb,
    eqZ_eval, pack_eval, pick_eval, into_eval, whole_eval, first_pair, after_pair] at h
  obtain ⟨xs, hx, hlx⟩ := frames_of_count h.1
  obtain ⟨ys, hy, hly⟩ := frames_of_count h.2.1
  rw [sumZ_frames hx hy]
  rw [hd] at hlx hly
  have aux (zs : List Word) (hl : zs.length = n) :
      zs.map decodeNat = List.ofFn (fun j : Fin n => decodeNat (zs.getD j [])) := by
    apply List.ext_getElem (by simpa using hl)
    intro j hj hk
    have hlt : j < zs.length := by simpa using hj
    simp only [List.getElem_map, List.getElem_ofFn, List.getD_eq_getElem _ _ hlt]
  rw [aux _ hlx, aux _ hly, List.sum_ofFn, List.sum_ofFn]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨b, hm, he⟩ := index_exists hr j
  have hh := h.2.2 b hm
  simp only [signed, first_pair, after_pair, frameAt_frames hx, frameAt_frames hy, he] at hh
  have he' := hf b hm
  have hj : (⟨decodeNat b, index_lt hr hm⟩ : Fin n) = j := Fin.ext he
  rw [hj] at he'
  exact hh.trans he'

private theorem sumCheck_complete {d r t : Field} {s : Word} {n : ℕ} {bs : List Word}
    {term : (Field → Field) → Field → Field} {f : Fin n → ℤ}
    (hd : decodeNat (d.1 s) = n) (hb : undelimitBlocks (r.1 s) = some bs)
    (hr : bs.map decodeNat = List.range n)
    (hf : ∀ b (h : b ∈ bs),
      signed ((term (fun g => into g (first whole)) (rest whole)).1 (pair s b)) =
        f ⟨decodeNat b, index_lt hr h⟩)
    (ht : t.1 s = termTable f) :
    (sumCheck d r t term).1 s = true := by
  simp only [sumCheck, both_eval, count_eval, first_eval, rest_eval, every_eval hb, eqZ_eval,
    pack_eval, pick_eval, into_eval, whole_eval, first_pair, after_pair, ht, termTable,
    count_eval_of_frames (frames_table _), List.length_ofFn, hd, true_and]
  intro b hm
  rw [frameAt_table _ _ (index_lt hr hm), frameAt_table _ _ (index_lt hr hm),
    hf b hm]
  simp only [signed, first_pair, after_pair, decode_encodeNat]
  exact intOf_code _

/-! ### The verifier -/

private def atIndex (a : Word) (j : ℕ) : Word := frameAt (encodeNat j) a

private theorem frameAt_atIndex {a b : Word} {j : ℕ} (h : decodeNat b = j) :
    frameAt b a = atIndex a j := by
  unfold atIndex frameAt
  simp [h]

private def readVector {n : ℕ} (a : Word) (j : Fin n) : ℤ := signed (atIndex a j)

private def readMatrix {n : ℕ} (a : Word) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j k => readVector (atIndex a j) k

private def zeroOr (s : Field) (i j : Field) : Field := choose (eqNat i j) s (zconst 0)

private def dotTest (d r t v : Field) (term : (Field → Field) → Field → Field) : Test :=
  both (sumCheck d r t term) (eqZ (sumZ t) v)

private def inverseTest (d r m a u t : Field) : Test :=
  every r fun up j => every (up r) fun lift k =>
    dotTest (lift (up d)) (lift (up r)) (pick (pick (lift (up t)) (lift j)) k)
      (zeroOr (lift (up u)) (lift j) k) fun expand l =>
        mulZ (pick (pick (expand (lift (up m))) (expand (lift j))) l)
          (pick (pick (expand (lift (up a))) l) (expand k))

private def productTest (d r m x v t : Field) : Test :=
  every r fun up j =>
    dotTest (up d) (up r) (pick (up t) j) (pick (up v) j) fun lift k =>
      mulZ (pick (lift (up x)) k) (pick (pick (lift (up m)) k) (lift j))

private def normTest (d r b K v t : Field) : Test :=
  both (sumCheck d r t fun up j =>
    let e := subZ (pick (up v) j) (pick (up b) j)
    mulZ e e) (leZ (sumZ t) (pack (times K K) (nat 0)))

private def shapeTest (d m b K : Field) : Test :=
  both (count d m) (both (count d b) (both (ltNat (nat 0) K)
    (every m fun up row => count (up d) row)))

private def witnessField (w : Field) (j : ℕ) : Field := pick w (nat j)

@[simp] private theorem witnessField_eval (w : Field) (j : ℕ) (s : Word) :
    (witnessField w j).1 s = atIndex (w.1 s) j := rfl

private def verifier (x w : Field) : Test :=
  let d := witnessField w 0
  let r := witnessField w 1
  let u := witnessField w 2
  let c := witnessField w 3
  let v := witnessField w 4
  let a := witnessField w 5
  let ti := witnessField w 6
  let tp := witnessField w 7
  let tn := witnessField w 8
  let m := first x
  let b := first (rest x)
  let K := rest (rest x)
  let dec := polyDecodable_prod
    (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  both ⟨fun s => (bitDecode (α := ClosestVectorInstance) (x.1 s)).isSome, dec _ x.2⟩
    (both (shapeTest d m b K) (both (rangeCheck d r) (both (neg (eqZ u (zconst 0)))
      (both (inverseTest d r m a u ti) (both (productTest d r m c v tp)
        (normTest d r b K v tn))))))

private theorem atIndex_table {n : ℕ} (f : Fin n → Word) (j : Fin n) :
    atIndex (table f) j = f j := by
  unfold atIndex
  have h : decodeNat (encodeNat (j : ℕ)) < n := by simp
  simpa using frameAt_table (encodeNat (j : ℕ)) f h

private theorem readVector_table {n : ℕ} (f : Fin n → ℤ) (j : Fin n) :
    readVector (table fun k => bitEncode (code (f k))) j = f j := by
  simp [readVector, atIndex_table]

private theorem readMatrix_table {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    readMatrix (table fun j => table fun k => bitEncode (code (A j k))) = A := by
  ext j k
  simp [readMatrix, atIndex_table, readVector_table]

private theorem decode_atIndex {α : Type} [BitstringEncoding α] {s : Word} {xs : List α}
    (h : bitDecode s = some xs) (j : ℕ) (hj : j < xs.length) :
    bitDecode (atIndex s j) = some xs[j] := by
  have hlt : decodeNat (encodeNat j) < xs.length := by simpa using hj
  simpa [atIndex] using frameAt_decode h hlt

private theorem basis_of_decode {m : Word} {i : ClosestVectorInstance}
    (hm : bitDecode m = some i.1) (hw : ∀ row ∈ i.1, row.length = dim i) :
    readMatrix m = basisMatrix i := by
  ext j k
  have hj : (j : ℕ) < i.1.length := j.isLt
  have hk : (k : ℕ) < i.1[j.val].length := by
    rw [hw _ (List.getElem_mem hj)]
    exact k.isLt
  have hrow := decode_atIndex hm j.val hj
  have hp := decode_atIndex hrow k.val hk
  change signed (atIndex (atIndex m j) k) =
    intOf ((i.1.getD j []).getD k (0, 0))
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
  exact signed_of_decode hp

private theorem target_of_decode {b : Word} {i : ClosestVectorInstance}
    (hb : bitDecode b = some i.2.1) (hw : i.2.1.length = dim i) :
    (readVector b : Fin (dim i) → ℤ) = target i := by
  funext j
  have hj : (j : ℕ) < i.2.1.length := by rw [hw]; exact j.isLt
  change signed (atIndex b j) = intOf (i.2.1.getD j (0, 0))
  rw [List.getD_eq_getElem _ _ hj]
  exact signed_of_decode (decode_atIndex hb j hj)

private theorem shapeTest_iff {d m b K : Field} {s : Word} {i : ClosestVectorInstance}
    (hm : bitDecode (m.1 s) = some i.1) (hb : bitDecode (b.1 s) = some i.2.1)
    (hK : decodeNat (K.1 s) = i.2.2) :
    (shapeTest d m b K).1 s = true ↔ decodeNat (d.1 s) = dim i ∧
      (∀ row ∈ i.1, row.length = dim i) ∧ i.2.1.length = dim i ∧ 0 < i.2.2 := by
  simp only [shapeTest, both_eval, count_eval, ltNat_eval, nat_eval, decode_encodeNat, hK]
  have he : allF (fun c p => frameCountEq (d.1 c) p) s (m.1 s) =
      i.1.all (fun row => decide (row.length = decodeNat (d.1 s))) :=
    allF_decode hm (fun _ _ hr => frameCountEq_decode hr _)
  have he' : (every m fun up row => count (up d) row).1 s =
      allF (fun c p => frameCountEq (d.1 c) p) s (m.1 s) := by
    change allF (fun c p => (count (into d (first whole)) (rest whole)).1 (pair c p))
      s (m.1 s) = _
    simp only [count_eval, into_eval, first_eval, whole_eval, first_pair, rest_eval, after_pair]
  rw [he', he, frameCountEq_decode hm, frameCountEq_decode hb]
  simp only [decide_eq_true_eq, List.all_eq_true]
  unfold dim
  aesop

private theorem sumZ_termTable {n : ℕ} {f : Fin n → ℤ} {s : Word} {t : Field}
    (ht : t.1 s = termTable f) : signed ((sumZ t).1 s) = ∑ j, f j := by
  have hx : undelimitBlocks (firstFrame (t.1 s)) =
      some (List.ofFn fun j => encodeNat (code (f j)).1) := by simp [ht, termTable]
  have hy : undelimitBlocks (afterFrame (t.1 s)) =
      some (List.ofFn fun j => encodeNat (code (f j)).2) := by simp [ht, termTable]
  rw [sumZ_frames hx hy, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
  simp only [Function.comp_def, decode_encodeNat]
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => intOf_code (f j)

private theorem dotTest_sound {d r t v : Field} {s : Word} {n : ℕ} {bs : List Word}
    {term : (Field → Field) → Field → Field} {f : Fin n → ℤ}
    (hd : decodeNat (d.1 s) = n) (hb : undelimitBlocks (r.1 s) = some bs)
    (hr : bs.map decodeNat = List.range n)
    (hf : ∀ b (h : b ∈ bs),
      signed ((term (fun g => into g (first whole)) (rest whole)).1 (pair s b)) =
        f ⟨decodeNat b, index_lt hr h⟩)
    (h : (dotTest d r t v term).1 s = true) :
    (∑ j, f j) = signed (v.1 s) := by
  simp only [dotTest, both_eval, eqZ_eval] at h
  rw [← sumCheck_sound hd hb hr hf h.1]
  exact h.2

private theorem dotTest_complete {d r t v : Field} {s : Word} {n : ℕ} {bs : List Word}
    {term : (Field → Field) → Field → Field} {f : Fin n → ℤ}
    (hd : decodeNat (d.1 s) = n) (hb : undelimitBlocks (r.1 s) = some bs)
    (hr : bs.map decodeNat = List.range n)
    (hf : ∀ b (h : b ∈ bs),
      signed ((term (fun g => into g (first whole)) (rest whole)).1 (pair s b)) =
        f ⟨decodeNat b, index_lt hr h⟩)
    (ht : t.1 s = termTable f) (hv : (∑ j, f j) = signed (v.1 s)) :
    (dotTest d r t v term).1 s = true := by
  simp only [dotTest, both_eval, eqZ_eval]
  exact ⟨sumCheck_complete hd hb hr hf ht, (sumZ_termTable ht).trans hv⟩


private theorem frameAt_as_index (a j : Word) : frameAt j a = atIndex a (decodeNat j) :=
  frameAt_atIndex rfl

private theorem inverseTest_sound {d r m a u t : Field} {s : Word}
    {n : ℕ} {bs : List Word} (hd : decodeNat (d.1 s) = n)
    (hb : undelimitBlocks (r.1 s) = some bs) (hr : bs.map decodeNat = List.range n)
    (h : (inverseTest d r m a u t).1 s = true) :
    (readMatrix (m.1 s) * readMatrix (a.1 s) : Matrix (Fin n) (Fin n) ℤ) =
      signed (u.1 s) • 1 := by
  ext j k
  rw [Matrix.mul_apply]
  obtain ⟨p, hp, ep⟩ := index_exists hr j
  obtain ⟨q, hq, eq⟩ := index_exists hr k
  rw [inverseTest, every_eval hb] at h
  have houter := h p hp
  rw [every_eval (by simpa only [into_eval, first_eval, whole_eval, first_pair] using hb)] at houter
  have hinner := houter q hq
  have hh := dotTest_sound
    (f := fun l => readMatrix (m.1 s) j l * readMatrix (a.1 s) l k)
    (by simpa only [into_eval, first_eval, whole_eval, first_pair] using hd)
    (by simpa only [into_eval, first_eval, whole_eval, first_pair] using hb) hr
    (by
      intro b hm
      simp only [mulZ_eval, pick_eval, into_eval, first_eval, rest_eval, whole_eval, first_pair,
        after_pair, frameAt_as_index, readMatrix, Matrix.of_apply, readVector, ep, eq]) hinner
  simpa [zeroOr, eqNat, ep, eq, Matrix.one_apply, Fin.ext_iff, apply_ite signed, mul_ite] using hh

private theorem inverseTest_complete {d r m a u t : Field} {s : Word}
    {n : ℕ} {bs : List Word} (hd : decodeNat (d.1 s) = n)
    (hb : undelimitBlocks (r.1 s) = some bs) (hr : bs.map decodeNat = List.range n)
    (ht : t.1 s = table fun j : Fin n => table fun k : Fin n =>
      termTable fun l => readMatrix (m.1 s) j l * readMatrix (a.1 s) l k)
    (h : (readMatrix (m.1 s) * readMatrix (a.1 s) : Matrix (Fin n) (Fin n) ℤ) =
      signed (u.1 s) • 1) : (inverseTest d r m a u t).1 s = true := by
  rw [inverseTest, every_eval hb]
  intro p hp
  rw [every_eval (by simpa only [into_eval, first_eval, whole_eval, first_pair] using hb)]
  intro q hq
  let j : Fin n := ⟨decodeNat p, index_lt hr hp⟩
  let k : Fin n := ⟨decodeNat q, index_lt hr hq⟩
  refine dotTest_complete
    (f := fun l => readMatrix (m.1 s) j l * readMatrix (a.1 s) l k) ?_ ?_ hr ?_ ?_ ?_
  · simpa only [into_eval, first_eval, whole_eval, first_pair] using hd
  · simpa only [into_eval, first_eval, whole_eval, first_pair] using hb
  · intro b hm
    simp only [mulZ_eval, pick_eval, into_eval, first_eval, rest_eval, whole_eval, first_pair,
      after_pair, frameAt_as_index, readMatrix, Matrix.of_apply, readVector, j, k]
  · simp only [pick_eval, into_eval, first_eval, rest_eval, whole_eval, first_pair,
      after_pair, frameAt_as_index, ht]
    change atIndex (atIndex _ j) k = _
    rw [atIndex_table, atIndex_table]
  · have hentry := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A j k) h
    simp only [Matrix.mul_apply] at hentry
    simpa [zeroOr, eqNat, Matrix.one_apply, Fin.ext_iff, j, k, apply_ite signed, mul_ite]
      using hentry

private theorem productTest_sound {d r m x v t : Field} {s : Word}
    {n : ℕ} {bs : List Word} (hd : decodeNat (d.1 s) = n)
    (hb : undelimitBlocks (r.1 s) = some bs) (hr : bs.map decodeNat = List.range n)
    (h : (productTest d r m x v t).1 s = true) :
    (Matrix.vecMul (readVector (x.1 s)) (readMatrix (m.1 s)) : Fin n → ℤ) =
      readVector (v.1 s) := by
  funext j
  rw [Matrix.vecMul, dotProduct]
  obtain ⟨p, hp, ep⟩ := index_exists hr j
  rw [productTest, every_eval hb] at h
  have hh := dotTest_sound
    (f := fun l => readVector (x.1 s) l * readMatrix (m.1 s) l j)
    (by simpa only [into_eval, first_eval, whole_eval, first_pair] using hd)
    (by simpa only [into_eval, first_eval, whole_eval, first_pair] using hb) hr
    (by
      intro b hm
      simp only [mulZ_eval, pick_eval, into_eval, first_eval, rest_eval, whole_eval, first_pair,
        after_pair, frameAt_as_index, readMatrix, Matrix.of_apply, readVector, ep]) (h p hp)
  simpa only [pick_eval, into_eval, first_eval, whole_eval, first_pair, rest_eval, after_pair,
    frameAt_as_index, ep, readVector] using hh

private theorem productTest_complete {d r m x v t : Field} {s : Word}
    {n : ℕ} {bs : List Word} (hd : decodeNat (d.1 s) = n)
    (hb : undelimitBlocks (r.1 s) = some bs) (hr : bs.map decodeNat = List.range n)
    (ht : t.1 s = table fun j : Fin n =>
      termTable fun l => readVector (x.1 s) l * readMatrix (m.1 s) l j)
    (h : (Matrix.vecMul (readVector (x.1 s)) (readMatrix (m.1 s)) : Fin n → ℤ) =
      readVector (v.1 s)) : (productTest d r m x v t).1 s = true := by
  rw [productTest, every_eval hb]
  intro p hp
  let j : Fin n := ⟨decodeNat p, index_lt hr hp⟩
  refine dotTest_complete
    (f := fun l => readVector (x.1 s) l * readMatrix (m.1 s) l j) ?_ ?_ hr ?_ ?_ ?_
  · simpa only [into_eval, first_eval, whole_eval, first_pair] using hd
  · simpa only [into_eval, first_eval, whole_eval, first_pair] using hb
  · intro b hm
    simp only [mulZ_eval, pick_eval, into_eval, first_eval, rest_eval, whole_eval, first_pair,
      after_pair, frameAt_as_index, readMatrix, Matrix.of_apply, readVector, j]
  · simp only [pick_eval, into_eval, first_eval, rest_eval, whole_eval, first_pair,
      after_pair, frameAt_as_index, ht]
    change atIndex _ j = _
    rw [atIndex_table]
  · have he := congrFun h j
    simpa only [Matrix.vecMul, dotProduct, pick_eval, into_eval, first_eval, whole_eval, first_pair,
      rest_eval, after_pair, frameAt_as_index, j, readVector] using he

private theorem normTest_sound {d r b K v t : Field} {s : Word}
    {n : ℕ} {bs : List Word} (hd : decodeNat (d.1 s) = n)
    (hb : undelimitBlocks (r.1 s) = some bs) (hr : bs.map decodeNat = List.range n)
    (h : (normTest d r b K v t).1 s = true) :
    (∑ j : Fin n, (readVector (v.1 s) j - readVector (b.1 s) j) ^ 2) ≤
      (decodeNat (K.1 s) : ℤ) ^ 2 := by
  simp only [normTest, both_eval, leZ_eval] at h
  rw [sumCheck_sound hd hb hr (f := fun j =>
      (readVector (v.1 s) j - readVector (b.1 s) j) ^ 2)
      (by
        intro p hp
        simp only [mulZ_eval, subZ_eval, pick_eval, into_eval, first_eval, rest_eval, whole_eval,
          first_pair, after_pair, frameAt_as_index, readVector, pow_two]) h.1] at h
  simpa [signed, pow_two, Nat.cast_mul] using h.2

private theorem normTest_complete {d r b K v t : Field} {s : Word}
    {n : ℕ} {bs : List Word} (hd : decodeNat (d.1 s) = n)
    (hb : undelimitBlocks (r.1 s) = some bs) (hr : bs.map decodeNat = List.range n)
    (ht : t.1 s = termTable fun j : Fin n => (readVector (v.1 s) j - readVector (b.1 s) j) ^ 2)
    (h : (∑ j : Fin n, (readVector (v.1 s) j - readVector (b.1 s) j) ^ 2) ≤
      (decodeNat (K.1 s) : ℤ) ^ 2) : (normTest d r b K v t).1 s = true := by
  simp only [normTest, both_eval, leZ_eval]
  refine ⟨sumCheck_complete hd hb hr ?_ ht, ?_⟩
  · intro p hp
    simp only [mulZ_eval, subZ_eval, pick_eval, into_eval, first_eval, rest_eval, whole_eval,
      first_pair, after_pair, frameAt_as_index, readVector, pow_two]
  · rw [sumZ_termTable ht]
    simpa [signed, pow_two, Nat.cast_mul] using h

/-! ### Correctness of the verifier -/

private def rawVerify (x w : Word) : Bool :=
  (verifier (first whole) (rest whole)).1 (pair x w)

private def verify (p : Word × Word) : Bool := rawVerify p.1 p.2

private theorem isPolyTime_verify : IsPolyTime verify := by
  let check := verifier (first whole) (rest whole)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hp := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  apply polyFromRaw (hp.comp check.2)
  rintro ⟨x, w⟩
  change check.1 (pair (unframeBits (firstFrame (pair (bitEncode x) (bitEncode w))))
    (unframeBits (afterFrame (pair (bitEncode x) (bitEncode w))))) = check.1 (pair x w)
  rw [first_pair, after_pair, unframeBits_encode, unframeBits_encode]

private theorem rawVerify_decodes {p w : Word} (h : rawVerify p w = true) :
    (bitDecode (α := ClosestVectorInstance) p).isSome = true := by
  simp only [rawVerify, verifier, both_eval] at h
  simpa only [first_eval, whole_eval, first_pair] using h.1

private theorem rawVerify_sound {p w : Word} {i : ClosestVectorInstance}
    (hi : bitDecode p = some i) (h : rawVerify p w = true) :
    WellFormed i ∧ ClosestVectorFeasible i := by
  let s := pair p w
  let dw := witnessField (rest whole) 0
  let r := witnessField (rest whole) 1
  let u := witnessField (rest whole) 2
  let c := witnessField (rest whole) 3
  let v := witnessField (rest whole) 4
  let a := witnessField (rest whole) 5
  let ti := witnessField (rest whole) 6
  let tp := witnessField (rest whole) 7
  let tn := witnessField (rest whole) 8
  let m := first (first whole)
  let b := first (rest (first whole))
  let K := rest (rest (first whole))
  have hm : bitDecode (m.1 s) = some i.1 := by
    simpa only [m, s, first_eval, whole_eval, first_pair] using (decode_pair_fields hi).1
  have hbk := decode_pair_fields (decode_pair_fields hi).2
  have hb : bitDecode (b.1 s) = some i.2.1 := by
    simpa only [b, s, first_eval, rest_eval, whole_eval, first_pair] using hbk.1
  have hK : decodeNat (K.1 s) = i.2.2 := by
    simp only [K, s, rest_eval, first_eval, whole_eval, first_pair]
    exact Option.some.inj hbk.2
  simp only [rawVerify, verifier, both_eval] at h
  obtain ⟨_, hshape, hr, hu, ha, hp, hn⟩ := h
  obtain ⟨hd, hrows, hbLen, hkpos⟩ :=
    (shapeTest_iff (d := dw) hm hb hK).mp hshape
  obtain ⟨bs, hbs, hr⟩ := (rangeCheck_iff dw r s).mp hr
  rw [hd] at hr
  have hd0 : signed (u.1 s) ≠ 0 := by
    simpa only [neg_eval, eqZ_eval, zconst_eval, signed_code] using hu
  have hM : (readMatrix (m.1 s) : Matrix (Fin (dim i)) (Fin (dim i)) ℤ) = basisMatrix i :=
    basis_of_decode hm hrows
  have hB := target_of_decode hb hbLen
  have hA := inverseTest_sound (a := a) (t := ti) hd hbs hr ha
  have hP := productTest_sound (x := c) (t := tp) hd hbs hr hp
  have hN := normTest_sound (t := tn) hd hbs hr hn
  rw [hM] at hA hP
  rw [hB, ← hP, hK] at hN
  exact ⟨⟨hrows, det_ne_zero_of_scaled_right_inverse hA hd0, hbLen, hkpos⟩,
    ⟨readVector (c.1 s), hN⟩⟩

private def vectorWord {n : ℕ} (v : Fin n → ℤ) : Word :=
  table fun j => bitEncode (code (v j))

private def certificate (i : ClosestVectorInstance) (x : Fin (dim i) → ℤ) : Word :=
  let A := basisMatrix i
  let v := Matrix.vecMul x A
  listWord [encodeNat (dim i), table (fun j : Fin (dim i) => encodeNat j),
    bitEncode (code A.det), vectorWord x, vectorWord v, table (fun j => vectorWord (A.adjugate j)),
    table (fun j => table fun k => termTable fun l => A j l * A.adjugate l k),
    table (fun j => termTable fun l => x l * A l j),
    termTable (fun j => (v j - target i j) ^ 2)]

private theorem rawVerify_complete {p : Word} {i : ClosestVectorInstance}
    (hi : bitDecode p = some i) (hw : WellFormed i) {x : Fin (dim i) → ℤ}
    (hx : ∑ j, (Matrix.vecMul x (basisMatrix i) j - target i j) ^ 2 ≤ (i.2.2 : ℤ) ^ 2) :
    rawVerify p (certificate i x) = true := by
  let n := dim i
  let A := basisMatrix i
  let V := Matrix.vecMul x A
  let s := pair p (certificate i x)
  let dw := witnessField (rest whole) 0
  let r := witnessField (rest whole) 1
  let u := witnessField (rest whole) 2
  let c := witnessField (rest whole) 3
  let v := witnessField (rest whole) 4
  let a := witnessField (rest whole) 5
  let ti := witnessField (rest whole) 6
  let tp := witnessField (rest whole) 7
  let tn := witnessField (rest whole) 8
  let m := first (first whole)
  let b := first (rest (first whole))
  let K := rest (rest (first whole))
  let bs := List.ofFn (fun j : Fin n => encodeNat j)
  have hwfield (j : ℕ) : (witnessField (rest whole) j).1 s =
      ([encodeNat n, table (fun j : Fin n => encodeNat j), bitEncode (code A.det),
        vectorWord x, vectorWord V, table (fun j => vectorWord (A.adjugate j)),
        table (fun j => table fun k => termTable fun l => A j l * A.adjugate l k),
        table (fun j => termTable fun l => x l * A l j),
        termTable (fun j => (V j - target i j) ^ 2)] : List Word).getD j [] := by
    simp only [witnessField_eval, rest_eval, whole_eval, s, after_pair, atIndex,
      frameAt_frames (frames_listWord _), decode_encodeNat, certificate, A, V, n]
  have hrw : r.1 s = table (fun j : Fin n => encodeNat j) := hwfield 1
  have hd : decodeNat (dw.1 s) = n := by
    change decodeNat ((witnessField (rest whole) 0).1 s) = _
    rw [hwfield]
    exact decode_encodeNat _
  have hr : undelimitBlocks (r.1 s) = some bs := by rw [hrw]; exact frames_table _
  have hri : bs.map decodeNat = List.range n := by
    apply List.ext_getElem (by simp [bs])
    intro j h₁ h₂
    simp [bs]
  have hU : signed (u.1 s) = A.det := by
    change signed ((witnessField (rest whole) 2).1 s) = _
    rw [hwfield]
    exact signed_code _
  have hX : (readVector (c.1 s) : Fin n → ℤ) = x := by
    change (readVector ((witnessField (rest whole) 3).1 s) : Fin n → ℤ) = x
    rw [hwfield]
    exact funext (readVector_table x)
  have hV : (readVector (v.1 s) : Fin n → ℤ) = V := by
    change (readVector ((witnessField (rest whole) 4).1 s) : Fin n → ℤ) = V
    rw [hwfield]
    exact funext (readVector_table V)
  have hA : (readMatrix (a.1 s) : Matrix (Fin n) (Fin n) ℤ) = A.adjugate := by
    change (readMatrix ((witnessField (rest whole) 5).1 s) : Matrix (Fin n) (Fin n) ℤ) =
      A.adjugate
    rw [hwfield]
    exact readMatrix_table _
  have hm : bitDecode (m.1 s) = some i.1 := by
    simpa only [m, s, first_eval, whole_eval, first_pair] using (decode_pair_fields hi).1
  have hbk := decode_pair_fields (decode_pair_fields hi).2
  have hb : bitDecode (b.1 s) = some i.2.1 := by
    simpa only [b, s, first_eval, rest_eval, whole_eval, first_pair] using hbk.1
  have hK : decodeNat (K.1 s) = i.2.2 := by
    simp only [K, s, rest_eval, first_eval, whole_eval, first_pair]
    exact Option.some.inj hbk.2
  have hM : (readMatrix (m.1 s) : Matrix (Fin n) (Fin n) ℤ) = A := basis_of_decode hm hw.1
  have hB := target_of_decode hb hw.2.2.1
  simp only [rawVerify, verifier, both_eval]
  refine ⟨by simp [hi], (shapeTest_iff hm hb hK).mpr ⟨hd, hw.1, hw.2.2⟩,
    (rangeCheck_iff dw r s).mpr ⟨bs, hr, by rw [hd]; exact hri⟩, ?_, ?_, ?_, ?_⟩
  · change (neg (eqZ u (zconst 0))).1 s = true
    simpa only [neg_eval, eqZ_eval, zconst_eval, signed_code, hU] using hw.2.1
  · apply inverseTest_complete (m := m) (a := a) (u := u) (t := ti) hd hr hri
    · rw [hM, hA]
      exact hwfield 6
    · rw [hM, hA, hU]
      exact Matrix.mul_adjugate A
  · apply productTest_complete (m := m) (x := c) (v := v) (t := tp) hd hr hri
    · rw [hM, hX]
      exact hwfield 7
    · rw [hM, hX, hV]
  · apply normTest_complete (b := b) (K := K) (v := v) (t := tn) hd hr hri
    · rw [hV, hB]
      exact hwfield 8
    · rwa [hV, hB, hK]

/-! ### The polynomial certificate bound -/

private theorem decoded_bounds {p : Word} {i : ClosestVectorInstance}
    (hi : bitDecode p = some i) :
    dim i ≤ p.length ∧ (∀ j k, |basisMatrix i j k| ≤ (2 : ℤ) ^ (p.length + 2)) ∧
      (∀ j, |target i j| ≤ (2 : ℤ) ^ (p.length + 2)) ∧
      (i.2.2 : ℤ) ≤ (2 : ℤ) ^ (p.length + 2) := by
  obtain ⟨m, bk, rfl, hm, hbk⟩ := decoded_pair_parts hi
  obtain ⟨b, K, rfl, hb, hK⟩ := decoded_pair_parts hbk
  have hmLen : m.length ≤ (delimit m ++ (delimit b ++ K)).length := by simp; omega
  have hbLen : b.length ≤ (delimit m ++ (delimit b ++ K)).length := by simp; omega
  have hkLen : K.length ≤ (delimit m ++ (delimit b ++ K)).length := by
    simp only [List.length_append, length_delimit]
    omega
  have hk := nat_lt_of_decode hK
  refine ⟨(decoded_list_length_le hm).trans hmLen, ?_, ?_, ?_⟩
  · intro j k
    change |intOf ((i.1.getD j []).getD k (0, 0))| ≤ _
    have hj : (j : ℕ) < i.1.length := j.isLt
    rw [List.getD_eq_getElem _ _ hj]
    by_cases h : (k : ℕ) < i.1[j.val].length
    · rw [List.getD_eq_getElem _ _ h]
      obtain ⟨a, ha, haLen⟩ := decode_member hm (List.getElem_mem hj)
      obtain ⟨z, hz, hzLen⟩ := decode_member ha (List.getElem_mem h)
      exact (pair_bound hz).le.trans
        (pow_le_pow_right₀ (by decide) (by omega))
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
      simp [intOf]
  · intro j
    change |intOf (i.2.1.getD j (0, 0))| ≤ _
    by_cases h : (j : ℕ) < i.2.1.length
    · rw [List.getD_eq_getElem _ _ h]
      obtain ⟨z, hz, hzLen⟩ := decode_member hb (List.getElem_mem h)
      exact (pair_bound hz).le.trans
        (pow_le_pow_right₀ (by decide) (by omega))
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
      simp [intOf]
  · have hh : i.2.2 ≤ 2 ^ ((delimit m ++ (delimit b ++ K)).length + 2) :=
      hk.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact_mod_cast hh

private theorem abs_mul_bound {x y : ℤ} {a b : ℕ}
    (hx : |x| ≤ (2 : ℤ) ^ a) (hy : |y| ≤ (2 : ℤ) ^ b) :
    |x * y| ≤ (2 : ℤ) ^ (a + b) := by
  rw [abs_mul, pow_add]
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

private theorem encoded_abs_bound {z : ℤ} {e : ℕ} (h : |z| ≤ (2 : ℤ) ^ e) :
    (encodeNat (code z).1).length ≤ e + 1 ∧
      (encodeNat (code z).2).length ≤ e + 1 ∧ (bitEncode (code z)).length ≤ 3 * (e + 1) + 1 := by
  have hpow : |z| < (2 : ℤ) ^ (e + 1) := by
    rw [pow_succ]
    have hh : (0 : ℤ) < (2 : ℤ) ^ e := by positivity
    omega
  have h₁ : (code z).1 < 2 ^ (e + 1) := by
    rw [abs_lt] at hpow
    have ht : (0 : ℤ) < (2 : ℤ) ^ (e + 1) := by positivity
    have h' : ((z.toNat : ℕ) : ℤ) < (2 : ℤ) ^ (e + 1) := by omega
    exact_mod_cast h'
  have h₂ : (code z).2 < 2 ^ (e + 1) := by
    rw [abs_lt] at hpow
    have ht : (0 : ℤ) < (2 : ℤ) ^ (e + 1) := by positivity
    have h' : (((-z).toNat : ℕ) : ℤ) < (2 : ℤ) ^ (e + 1) := by omega
    exact_mod_cast h'
  have hs := Nat.size_le.mpr h₁
  have ht := Nat.size_le.mpr h₂
  rw [BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.length_encodeNat,
    BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

private theorem listWord_length_le {xs : List Word} {l : ℕ}
    (h : ∀ w ∈ xs, w.length ≤ l) : (listWord xs).length ≤ xs.length * (2 * l + 1) := by
  induction xs with
  | nil => simp [listWord]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hi := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    change (delimit x ++ listWord xs).length ≤ (xs.length + 1) * (2 * l + 1)
    simp only [List.length_append, length_delimit, Nat.add_mul, one_mul]
    omega

private def layer (m l : ℕ) : ℕ := m * (2 * l + 1)

private theorem layer_ge (m l : ℕ) (hm : 1 ≤ m) : l ≤ layer m l := by
  unfold layer
  calc
    l ≤ 1 * (2 * l + 1) := by omega
    _ ≤ m * (2 * l + 1) := Nat.mul_le_mul_right _ hm

private theorem table_length_le {n m l : ℕ} {f : Fin n → Word} (hn : n ≤ m)
    (hf : ∀ j, (f j).length ≤ l) : (table f).length ≤ layer m l := by
  have h := listWord_length_le (xs := List.ofFn f) (l := l) fun w hw => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
    exact hf j
  exact (by simpa only [table, List.length_ofFn] using h : (table f).length ≤ n * (2 * l + 1)).trans
    (Nat.mul_le_mul_right _ hn)

private theorem termTable_length_le {n m e l : ℕ} {f : Fin n → ℤ}
    (hn : n ≤ m) (he : e + 1 ≤ l) (hf : ∀ j, |f j| ≤ (2 : ℤ) ^ e) :
    (termTable f).length ≤ 3 * layer m l + 1 := by
  have h₁ := table_length_le (l := l) (f := fun j => encodeNat (code (f j)).1) hn
    fun j => (encoded_abs_bound (hf j)).1.trans he
  have h₂ := table_length_le (l := l) (f := fun j => encodeNat (code (f j)).2) hn
    fun j => (encoded_abs_bound (hf j)).2.1.trans he
  simp only [termTable, pair, List.length_append, length_delimit]
  omega

private noncomputable def certificateBound : Polynomial ℕ :=
  let m := Polynomial.X + 2
  let l := 30 * m * m + 4
  let t (w : Polynomial ℕ) := m * (2 * w + 1)
  9 * (2 * t (t (3 * t l + 1)) + 1)

private theorem certificate_length {i : ClosestVectorInstance} {p : Word}
    (hi : bitDecode p = some i) (hw : WellFormed i) {x : Fin (dim i) → ℤ}
    (hx : ∑ j, (Matrix.vecMul x (basisMatrix i) j - target i j) ^ 2 ≤ (i.2.2 : ℤ) ^ 2) :
    (certificate i x).length ≤ certificateBound.eval p.length := by
  obtain ⟨hn, hA, hb, hK⟩ := decoded_bounds hi
  let m := p.length + 2
  let n := dim i
  let A := basisMatrix i
  let v := Matrix.vecMul x A
  let l := 30 * m * m + 4
  let e := 8 * m * m
  let t := 3 * layer m l + 1
  let L := layer m (layer m t)
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hn' : n ≤ m := by dsimp [m, n]; omega
  have hpow : n ≤ 2 ^ m := hn'.trans (Nat.lt_two_pow_self).le
  have hadj (j k : Fin n) : |A.adjugate j k| ≤ (2 : ℤ) ^ (2 * m * n) :=
    adjugate_bound A hpow hA j k
  have hv := lattice_point_bound i x m hb hK hx
  have hcoef := coefficient_bound hpow hA hw.2.1 hv
  have hdet : |A.det| ≤ (2 : ℤ) ^ (2 * m * n) := det_bound A hpow hA
  change ∀ j k, |A j k| ≤ (2 : ℤ) ^ m at hA
  have hmono : ∀ {b}, b ≤ e → (2 : ℤ) ^ b ≤ 2 ^ e :=
    fun h => pow_le_pow_right₀ (by decide) h
  have hnm : m * n ≤ m * m := Nat.mul_le_mul_left m hn'
  have hxexp : m + (m + 1 + 2 * m * n) ≤ e := by
    dsimp [e]
    nlinarith
  have hl : 3 * (e + 1) + 1 ≤ l := by
    dsimp [l, e]
    nlinarith
  have hel : e + 1 ≤ l := by omega
  have hvb (j : Fin n) : |v j| ≤ (2 : ℤ) ^ e :=
    (hv j).trans (hmono (by dsimp [e]; nlinarith))
  have hab (j k : Fin n) : |A.adjugate j k| ≤ (2 : ℤ) ^ e :=
    (hadj j k).trans (hmono (by dsimp [e]; nlinarith))
  have hxb (j : Fin n) : |x j| ≤ (2 : ℤ) ^ e :=
    (hcoef j).trans (hmono hxexp)
  have hdt : |A.det| ≤ (2 : ℤ) ^ e :=
    hdet.trans (hmono (by dsimp [e]; nlinarith))
  have hmi (j k q : Fin n) : |A j q * A.adjugate q k| ≤ (2 : ℤ) ^ e :=
    (abs_mul_bound (hA j q) (hadj q k)).trans (hmono (by dsimp [e]; nlinarith))
  have hmp (j q : Fin n) : |x q * A q j| ≤ (2 : ℤ) ^ e :=
    (abs_mul_bound (hcoef q) (hA q j)).trans (hmono (by dsimp [e]; nlinarith))
  have hmn (j : Fin n) : |(v j - target i j) ^ 2| ≤ (2 : ℤ) ^ e := by
    have hs : |v j - target i j| ≤ (2 : ℤ) ^ (m + 2) := by
      have ht := abs_sub_le (v j) 0 (target i j)
      simp only [sub_zero, zero_sub, abs_neg] at ht
      have h₁ : |v j| ≤ (2 : ℤ) ^ (m + 1) := hv j
      have h₂ : |target i j| ≤ (2 : ℤ) ^ m := hb j
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ, pow_succ (2 : ℤ) m]
      rw [pow_succ] at h₁
      have hn : (0 : ℤ) ≤ (2 : ℤ) ^ m := by positivity
      linarith
    rw [pow_two]
    exact (abs_mul_bound hs hs).trans (hmono (by dsimp [e]; nlinarith))
  have hslot (f : Fin n → ℤ) (hf : ∀ j, |f j| ≤ (2 : ℤ) ^ e) :
      (vectorWord f).length ≤ layer m l :=
    table_length_le hn' fun j => (encoded_abs_bound (hf j)).2.2.trans hl
  have hscalar : l ≤ L := by
    have h := layer_ge m l (by omega)
    have h' : l ≤ t := by dsimp [t]; omega
    exact h'.trans ((layer_ge m t (by omega)).trans (layer_ge m (layer m t) (by omega)))
  have hstep : layer m l ≤ t := by dsimp [t]; omega
  have htL : t ≤ L := (layer_ge m t (by omega)).trans (layer_ge m (layer m t) (by omega))
  have hvec : layer m l ≤ L := hstep.trans htL
  have htab : layer m t ≤ L := layer_ge _ _ (by omega)
  have hsize (j : ℕ) (hj : j ≤ m) : (encodeNat j).length ≤ l := by
    rw [BinaryNatEncoding.length_encodeNat]
    have h := Nat.size_le.mpr (hj.trans_lt Nat.lt_two_pow_self)
    dsimp [l]
    omega
  have hfields : ∀ w ∈
      [encodeNat n, table (fun j : Fin n => encodeNat j), bitEncode (code A.det),
        vectorWord x, vectorWord v, table (fun j => vectorWord (A.adjugate j)),
        table (fun j => table fun k => termTable fun q => A j q * A.adjugate q k),
        table (fun j => termTable fun q => x q * A q j),
        termTable (fun j => (v j - target i j) ^ 2)], w.length ≤ L := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hsize _ hn').trans hscalar
    · exact (table_length_le hn' fun j => hsize j (j.isLt.le.trans hn')).trans hvec
    · exact ((encoded_abs_bound hdt).2.2.trans hl).trans hscalar
    · exact (hslot _ hxb).trans hvec
    · exact (hslot _ hvb).trans hvec
    · exact (table_length_le (l := t) hn' fun j => (hslot _ (hab j)).trans hstep).trans htab
    · exact table_length_le hn' fun j => table_length_le hn' fun k =>
        termTable_length_le hn' hel (hmi j k)
    · exact (table_length_le hn' fun j => termTable_length_le hn' hel (hmp j)).trans htab
    · exact (termTable_length_le hn' hel hmn).trans htL
  have hc := listWord_length_le hfields
  change (certificate i x).length ≤ 9 * (2 * L + 1) at hc
  simpa [certificateBound, m, l, L, t, layer] using hc

/-- **CLOSEST VECTOR PROBLEM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem closestVector_mem_NP :
    closestVectorDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨certificateBound, verify, isPolyTime_verify, fun p => ?_⟩
  cases hd : bitDecode (α := ClosestVectorInstance) p with
  | none =>
    simp only [closestVectorDec, hd, Bool.false_eq_true, false_iff]
    rintro ⟨w, _, hw⟩
    change rawVerify p w = true at hw
    have ht := rawVerify_decodes hw
    simp [hd] at ht
  | some i =>
    simp only [closestVectorDec, hd, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, x, hx⟩
      refine ⟨certificate i x, certificate_length hd hw hx, ?_⟩
      exact rawVerify_complete hd hw hx
    · rintro ⟨w, -, h⟩
      exact rawVerify_sound hd h

end MetaMathlibExt.Complexity.NPComplete.ClosestVector
