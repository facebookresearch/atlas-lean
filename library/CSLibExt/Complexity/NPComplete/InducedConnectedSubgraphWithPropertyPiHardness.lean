/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPiDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArithMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.ClampedUnary
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hardness of finding a large connected induced subgraph with a hereditary property

We reduce from CLIQUE. If all cliques or all stars are allowed, we use a smallest number
of colors admitting a forbidden graph beneath a universal vertex. A binary inner product
mask realizes this obstruction in any sufficiently large selection from conflicting groups.
Otherwise Ramsey's theorem bounds the degree, and arbitrarily large connected examples
force every path to be allowed. In this case we join long path blocks.

All parameters depending on the property are fixed before we construct the reduction.
In particular, hardness does not use the polynomial-time test for the property.
-/

namespace MetaMathlibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPi

open MetaMathlibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPi
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Computability Finset SimpleGraph

private abbrev Bits := List Bool

/-! ### A mask realizing prescribed signs in large label sets -/

section Mask

private def wal (a b : ℕ) : ℤ :=
  if a = 0 then 1 else
    (if a % 2 = 1 ∧ b % 2 = 1 then -1 else 1) * wal (a / 2) (b / 2)
termination_by a

private theorem wal_lo (a b : ℕ) : wal a (2 * b) = wal (a / 2) b := by
  by_cases ha : a = 0
  · subst a; simp [wal]
  rw [wal, ite_eq_right ha, ite_eq_right (by omega), one_mul, show 2 * b / 2 = b by omega]

private theorem wal_hi (a b : ℕ) : wal a (2 * b + 1) =
    (if a % 2 = 1 then -1 else 1) * wal (a / 2) b := by
  by_cases ha : a = 0
  · subst a; simp [wal]
  rw [wal, ite_eq_right ha, show (2 * b + 1) % 2 = 1 by omega,
    show (2 * b + 1) / 2 = b by omega]
  simp

private lemma sumPairs (N : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range (2 * N), f i = ∑ j ∈ range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

-- Orthogonality on the next power-of-two square.
private theorem gram (d : ℕ) {a c : ℕ} (ha : a < 2 ^ d) (hc : c < 2 ^ d) :
    ∑ j ∈ range (2 ^ d), wal a j * wal c j = if a = c then (2 : ℤ) ^ d else 0 := by
  induction d generalizing a c with
  | zero =>
    simp only [pow_zero] at *
    have : a = 0 := by omega
    have : c = 0 := by omega
    subst a c; simp [wal]
  | succ d ih =>
    rw [pow_succ'] at ha hc ⊢
    rw [sumPairs]
    have h := ih (a := a / 2) (c := c / 2) (by omega) (by omega)
    by_cases hp : a % 2 = c % 2
    · have he : a = c ↔ a / 2 = c / 2 := by omega
      calc
        _ = 2 * ∑ j ∈ range (2 ^ d), wal (a / 2) j * wal (c / 2) j := by
          rw [mul_sum]; apply sum_congr rfl; intro j _
          rw [wal_lo, wal_lo, wal_hi, wal_hi, hp]; split <;> ring
        _ = _ := by rw [h, pow_succ']; split <;> split <;> omega
    · rw [ite_eq_right (show a ≠ c by omega)]
      apply sum_eq_zero; intro j _
      rw [wal_lo, wal_lo, wal_hi, wal_hi]; split <;> split <;> first | omega | ring

private theorem rectangle (d : ℕ) (A C : Finset ℕ) (ha : A ⊆ range (2 ^ d))
    (hc : C ⊆ range (2 ^ d)) :
    (∑ j ∈ C, ∑ i ∈ A, wal i j) ^ 2 ≤ (C.card : ℤ) * (A.card * (2 : ℤ) ^ d) := by
  have energy : ∑ j ∈ range (2 ^ d), (∑ i ∈ A, wal i j) ^ 2 = (A.card : ℤ) * 2 ^ d := by
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ i ∈ A, (2 : ℤ) ^ d := by
        apply sum_congr rfl; intro i hi
        rw [sum_comm, sum_eq_single_of_mem i hi]
        · simp [gram d (mem_range.mp (ha hi)) (mem_range.mp (ha hi))]
        · intro c hcm hci
          rw [gram d (mem_range.mp (ha hi)) (mem_range.mp (ha hcm)), ite_eq_right (Ne.symm hci)]
      _ = _ := by simp
  have cut := sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℤ)) (fun j => ∑ i ∈ A, wal i j)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cut
  refine cut.trans (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _))
  rw [← energy]
  exact sum_le_sum_of_subset_of_nonneg hc (by intros; exact sq_nonneg _)

variable (W : ℕ → ℕ → ℤ)

private def keep (x : ℕ) (C : Finset ℕ) (s : ℤ) := (C.filter fun y => W x y = s).erase x

-- Too many labels with too few continuations would bias a large rectangle.
private theorem fewBad {J t : ℕ} (hj : 0 < J) (A C : Finset ℕ) (hc : 8 * t ≤ C.card)
    (hct : 8 * J ≤ C.card) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hW : ∀ i j, W i j = 1 ∨ W i j = -1)
    (hrect : ∀ U ⊆ A, |∑ x ∈ U, ∑ y ∈ C, W x y| ≤ (J : ℤ) ^ 2) :
    (A.filter fun x => (keep W x C s).card < t).card ≤ J := by
  let U := A.filter fun x => (keep W x C s).card < t
  by_contra! h
  change J < U.card at h
  have bound : 2 * (s * ∑ x ∈ U, ∑ y ∈ C, W x y) ≤ -(U.card : ℤ) * C.card := by
    rw [mul_sum, mul_sum, neg_mul, ← nsmul_eq_mul, ← sum_const, ← sum_neg_distrib]
    apply sum_le_sum
    intro x hx
    let T := C.filter fun y => W x y = s
    have ht : (T.erase x).card < t := (mem_filter.mp hx).2
    have hsmall : T.card ≤ t := by have := pred_card_le_card_erase (s := T) (a := x); omega
    have he : s * ∑ y ∈ C, W x y = 2 * (T.card : ℤ) - C.card := by
      have hr : ∀ y, s * W x y = 2 * (if W x y = s then (1 : ℤ) else 0) - 1 := by
        intro y; rcases hW x y with hy | hy <;> rcases hs with rfl | rfl <;> norm_num [hy]
      rw [mul_sum]
      simp_rw [hr, sum_sub_distrib, ← mul_sum]
      simp [T]
    rw [he]; omega
  have hv := abs_le.mp (hrect U (filter_subset _ _))
  have hcj : 8 * (J : ℤ) ≤ C.card := by omega
  have hju : (J : ℤ) ≤ U.card := by omega
  have hp := mul_le_mul hju hcj (by omega) (by omega)
  have hpos : (0 : ℤ) < J := by omega
  rcases hs with rfl | rfl <;> nlinarith [mul_pos hpos hpos]

-- Fix a label outside the union of bad sets, then shrink the remaining pools.
private theorem embedSigns {α : Type} {J : ℕ} (hj : 0 < J) (B : Finset ℕ)
    (hW : ∀ i j, W i j = 1 ∨ W i j = -1) (hsym : ∀ i j, W i j = W j i)
    (hrect : ∀ U ⊆ B, ∀ C ⊆ B, |∑ x ∈ U, ∑ y ∈ C, W x y| ≤ (J : ℤ) ^ 2)
    (S : Finset α) (sign : α → α → ℤ)
    (hsg : ∀ i j, sign i j = 1 ∨ sign i j = -1) (hs : ∀ i j, sign i j = sign j i)
    (A : α → Finset ℕ) (ha : ∀ i ∈ S, A i ⊆ B) (hc : ∀ i ∈ S, 8 ^ S.card * J ≤ (A i).card) :
    ∃ f : α → ℕ, (∀ i ∈ S, f i ∈ A i) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      f i ≠ f j ∧ W (f i) (f j) = sign i j := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a S hn ih =>
    let t := 8 ^ S.card * J
    let bad (i : α) := (A a).filter fun x => (keep W x (A i) (sign a i)).card < t
    have ht : J ≤ t := Nat.le_mul_of_pos_left J (by exact Nat.pow_pos (by decide))
    have big (i) (hi : i ∈ insert a S) : 8 * t ≤ (A i).card := by
      simpa [t, card_insert_of_notMem hn, pow_succ', mul_assoc] using hc i hi
    have hb (i) (hi : i ∈ S) : (bad i).card ≤ J := by
      have hi' := mem_insert_of_mem (b := a) hi
      exact fewBad W hj (A a) (A i) (big i hi') (by have := big i hi'; omega)
        (sign a i) (hsg _ _) hW (fun U hU => hrect U
          (hU.trans (ha a (mem_insert_self _ _))) (A i) (ha i hi'))
    have hu := card_biUnion_le_card_mul S bad J hb
    have lt : S.card < 8 ^ (S.card + 1) := by
      have := Nat.lt_two_pow_self (n := S.card)
      have hpow : 2 ^ S.card ≤ 8 ^ S.card := Nat.pow_le_pow_left (by decide) _
      rw [pow_succ]; omega
    have hx := hc a (mem_insert_self _ _)
    rw [card_insert_of_notMem hn] at hx
    obtain ⟨x, hxA, hxb⟩ := exists_mem_notMem_of_card_lt_card
      (hu.trans_lt ((Nat.mul_lt_mul_of_pos_right lt hj).trans_le hx))
    let C := fun i => keep W x (A i) (sign a i)
    have cc (i) (hi : i ∈ S) : t ≤ (C i).card := by
      by_contra! hm
      exact hxb (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hxA, hm⟩⟩)
    have sub (i) (hi : i ∈ S) : C i ⊆ B := fun y hy =>
      ha i (mem_insert_of_mem hi) (mem_filter.mp (mem_erase.mp hy).2).1
    obtain ⟨f, hf, hpair⟩ := ih C sub cc
    have hget (i) (hi : i ∈ S) : f i ≠ x ∧ f i ∈ A i ∧ W x (f i) = sign a i :=
      ⟨(mem_erase.mp (hf i hi)).1, mem_filter.mp (mem_erase.mp (hf i hi)).2⟩
    refine ⟨fun i => if i = a then x else f i, ?_, ?_⟩
    · intro i hi; rcases mem_insert.mp hi with rfl | hi
      · simpa using hxA
      · simpa [ne_of_mem_of_not_mem hi hn] using (hget i hi).2.1
    · intro i hi j hj hij
      by_cases hi' : i = a
      · subst i
        have hj' : j ∈ S := (mem_insert.mp hj).resolve_left (Ne.symm hij)
        simp [Ne.symm hij, (hget j hj').1.symm, (hget j hj').2.2]
      have hiS := (mem_insert.mp hi).resolve_left hi'
      by_cases hj' : j = a
      · subst j
        simp only [ite_eq_right hi']
        exact ⟨(hget i hiS).1, (hsym _ _).trans ((hget i hiS).2.2.trans (hs _ _))⟩
      have hjS := (mem_insert.mp hj).resolve_left hj'
      simpa [hi', hj'] using hpair i hiS j hjS hij

private theorem wal_unit (a b : ℕ) : wal a b = 1 ∨ wal a b = -1 := by
  rw [wal]
  by_cases h : a = 0
  · simp [h]
  rw [ite_eq_right h]
  rcases wal_unit (a / 2) (b / 2) with he | he <;> rw [he] <;> split <;> norm_num
termination_by a

private theorem wal_zero (a : ℕ) : wal a 0 = 1 := by
  by_cases h : a = 0
  · subst a; simp [wal]
  rw [wal, ite_eq_right h]; simp [wal_zero (a / 2)]
termination_by a

private theorem wal_swap (a b : ℕ) : wal a b = wal b a := by
  by_cases h : a = 0
  · subst a; rw [wal_zero, wal]; simp
  by_cases h' : b = 0
  · subst b; rw [wal_zero, wal]; simp
  conv => lhs; rw [wal, ite_eq_right h]
  conv => rhs; rw [wal, ite_eq_right h']
  rw [wal_swap (a / 2) (b / 2)]
  simp only [and_comm]
termination_by a

private theorem wal_rectangle {q : ℕ} (hq : 0 < q) (A C : Finset ℕ) (ha : A ⊆ range (q ^ 4))
    (hc : C ⊆ range (q ^ 4)) :
    |∑ x ∈ A, ∑ y ∈ C, wal x y| ≤ ((↑(4 * q ^ 3 : ℕ)) : ℤ) ^ 2 := by
  let d := (q ^ 4).size
  have l : q ^ 4 < 2 ^ d := Nat.size_le.mp le_rfl
  have r : 2 ^ d ≤ 2 * q ^ 4 := by
    have hd : 0 < d := Nat.lt_size.mpr (by rw [pow_zero]; exact Nat.pow_pos hq)
    have ht : 2 ^ (d - 1) ≤ q ^ 4 := Nat.lt_size.mp (show d - 1 < d by omega)
    calc
      2 ^ d = 2 ^ (d - 1 + 1) := by rw [Nat.sub_add_cancel hd]
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ ht
  have sub := range_mono l.le
  have H := rectangle d A C (ha.trans sub) (hc.trans sub)
  rw [sum_comm] at H
  have hA : (A.card : ℤ) ≤ (q : ℤ) ^ 4 := by
    exact_mod_cast (card_le_card ha).trans (card_range _).le
  have hC : (C.card : ℤ) ≤ (q : ℤ) ^ 4 := by
    exact_mod_cast (card_le_card hc).trans (card_range _).le
  have hD : (2 : ℤ) ^ d ≤ 2 * (q : ℤ) ^ 4 := by exact_mod_cast r
  have p := mul_le_mul hC (mul_le_mul hA hD (by positivity) (by positivity))
    (by positivity) (by positivity)
  have g : (0 : ℤ) ≤ (q : ℤ) ^ 12 := by positivity
  push_cast
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [sq_abs]
  exact H.trans (p.trans (by nlinarith only [g]))

private theorem universal {h q : ℕ} (hq : 0 < q) (s : Fin h → Fin h → ℤ)
    (hs : ∀ i j, s i j = 1 ∨ s i j = -1) (hs' : ∀ i j, s i j = s j i)
    (A : Fin h → Finset ℕ) (ha : ∀ i, A i ⊆ range (q ^ 4))
    (hc : ∀ i, 8 ^ h * (4 * q ^ 3) ≤ (A i).card) :
    ∃ f : Fin h → ℕ, (∀ i, f i ∈ A i) ∧ ∀ i j, i ≠ j →
      f i ≠ f j ∧ wal (f i) (f j) = s i j := by
  simpa using embedSigns wal (J := 4 * q ^ 3) (by positivity) (range (q ^ 4)) wal_unit wal_swap
    (fun U hU C hC => wal_rectangle hq U C hU hC) univ s hs hs' A
    (fun i _ => ha i) (fun i _ => by simpa using hc i)

end Mask

/-! ### Polynomial-time tests on the label and input bits -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open BinaryNatArith

private def Test (p : Bits → Prop) : Prop :=
  ∃ f : Bits → Bool, IsPolyTime f ∧ ∀ x, f x = true ↔ p x

private theorem Test.and {p q : Bits → Prop} (a : Test p) (b : Test q) :
    Test fun x => p x ∧ q x := by
  obtain ⟨_, hf, h⟩ := a
  obtain ⟨_, hg, k⟩ := b
  exact ⟨_, combine Bool.and hf hg, by simp [h, k]⟩

private theorem Test.or {p q : Bits → Prop} (a : Test p) (b : Test q) :
    Test fun x => p x ∨ q x := by
  obtain ⟨_, hf, h⟩ := a
  obtain ⟨_, hg, k⟩ := b
  exact ⟨_, combine Bool.or hf hg, by simp [h, k]⟩

private theorem Test.not {p : Bits → Prop} (a : Test p) : Test fun x => ¬p x := by
  obtain ⟨_, hf, h⟩ := a
  exact ⟨_, polyNotB hf, by simp [← h]⟩

private theorem Test.branch {p : Bits → Prop} [DecidablePred p] {f g : Bits → Bits}
    (a : Test p) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => if p x then f x else g x := by
  obtain ⟨_, hb, h⟩ := a
  simpa only [h] using polyIte hb hf hg

private theorem same {f g : Bits → ℕ} (hf : PolyCount f) (hg : PolyCount g) :
    Test fun x => f x = g x := ⟨_, hf.eq hg, by simp⟩

private theorem smaller {f g : Bits → ℕ} (hf : PolyCount f) (hg : PolyCount g) :
    Test fun x => f x < g x := ⟨_, (hf.add (.const 1)).le hg, by simp⟩

private def step (q : Bool) (x y : Option Bool) : Bool × Bits :=
  (xor q (x.getD false && y.getD false), [])

private def finish (q : Bool) : Bits := if q then [true] else []

private theorem scan_wal (a b : ℕ) (q : Bool) :
    (zipScan step finish q (encodeNat a) (encodeNat b)).isEmpty = true ↔
      wal a b = if q then -1 else 1 := by
  by_cases ha : a = 0
  · subst a
    have right (bs : Bits) : zipScanRight step finish q bs = finish q := by
      induction bs with
      | nil => rfl
      | cons c cs ih => simpa [zipScanRight, step] using ih
    rw [show encodeNat 0 = [] by rfl, zipScan, right]
    cases q <;> simp [wal, finish]
  rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons ha, wal, ite_eq_right ha]
  by_cases hb : b = 0
  · subst b
    rw [show encodeNat 0 = [] by rfl, zipScan]
    simpa [step, show encodeNat 0 = [] by rfl] using scan_wal (a / 2) 0 q
  rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons hb, zipScan]
  simp only [step, Option.getD_some, List.nil_append, scan_wal (a / 2) (b / 2)]
  by_cases u : a % 2 = 1 <;> by_cases v : b % 2 = 1 <;> cases q <;> simp [u, v]
  omega
termination_by a

private theorem positiveSign {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    Test fun x => wal (a x) (b x) = 1 := by
  refine ⟨_, ((polyPack ha.binary hb.binary).comp (polyZipScan step finish false)).comp
    polyIsEmpty, ?_⟩
  intro x
  simp only [Function.comp_apply, ZipXor.splitDelim_delimit_append,
    BinaryNatEncoding.bitEncode_nat, scan_wal, Bool.false_eq_true, ↓reduceIte]

private def matchPair (c p : Bits) : Bool :=
  decide (decodeNat (firstFrame c) = decodeNat (firstFrame p)) &&
    decide (decodeNat (afterFrame c) = decodeNat (afterFrame p))

private def occurs (e : Bits) (i j : ℕ) : Prop := anyF matchPair (bitEncode (i, j)) e = true

private def joined (e : Bits) (i j : ℕ) : Prop := occurs e i j ∨ occurs e j i

private theorem occurs_iff (es : List (ℕ × ℕ)) (i j : ℕ) :
    occurs (bitEncode es) i j ↔ (i, j) ∈ es := by
  have h (u v : ℕ) : bitEncode (u, v) = delimit (encodeNat u) ++ encodeNat v := rfl
  unfold occurs anyF
  rw [show bitEncode es = ((es.map bitEncode).map delimit).flatten by rfl,
    undelimitBlocks_flatten_delimit]
  simp [List.any_eq_true, matchPair, h]

private theorem testOccurs {e : Bits → Bits} {a b : Bits → ℕ} (he : IsPolyTime e)
    (ha : PolyCount a) (hb : PolyCount b) : Test fun x => occurs (e x) (a x) (b x) := by
  refine ⟨_, polyAnyF (P := matchPair) ?_ (polyPack ha.binary hb.binary) he, fun _ => Iff.rfl⟩
  exact combine Bool.and (polyNatEq (polyFirstFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyFirstFrame)) (polyNatEq (polyFirstFrame.comp polyAfterFrame)
    (polyAfterFrame.comp polyAfterFrame))

private theorem testJoined {e : Bits → Bits} {a b : Bits → ℕ} (he : IsPolyTime e)
    (ha : PolyCount a) (hb : PolyCount b) : Test fun x => joined (e x) (a x) (b x) :=
  (testOccurs he ha hb).or (testOccurs he hb ha)

/-! ### A common edge-list encoding for the two constructions -/

private abbrev Group := ℕ × ℕ
private abbrev Point := Group × ℕ
private abbrev Rule := Point → Point → Prop

private def grid (a n p : ℕ) : List Point :=
  (List.range a ×ˢ List.range n) ×ˢ List.range p

private theorem in_grid {a n p : ℕ} {v : Point} :
    v ∈ grid a n p ↔ (v.1.1 < a ∧ v.1.2 < n) ∧ v.2 < p := by
  rcases v with ⟨⟨i, j⟩, t⟩
  simp [grid]

private def code (n p : ℕ) (v : Point) := v.2 + p * (v.1.2 + n * v.1.1)

private def number (a n p : ℕ) : {v // v ∈ grid a n p} ≃ Fin (a * n * p) :=
  let e : {v // v ∈ grid a n p} ≃ (Fin a × Fin n) × Fin p := {
    toFun v := ((⟨_, (in_grid.mp v.prop).1.1⟩, ⟨_, (in_grid.mp v.prop).1.2⟩),
      ⟨_, (in_grid.mp v.prop).2⟩)
    invFun v := ⟨((v.1.1, v.1.2), v.2), in_grid.mpr ⟨⟨v.1.1.isLt, v.1.2.isLt⟩, v.2.isLt⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  e.trans ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)

private theorem code_inj {a n p : ℕ} {x y : Point} (hx : x ∈ grid a n p)
    (hy : y ∈ grid a n p) (h : code n p x = code n p y) : x = y :=
  congrArg Subtype.val ((number a n p).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Fin.ext h))

open scoped Classical in
private noncomputable def edges (a n p : ℕ) (r : Rule) :=
  (((grid a n p) ×ˢ (grid a n p)).filter fun e =>
    decide (code n p e.1 < code n p e.2 ∧ r e.1 e.2)).map fun e =>
      (code n p e.1, code n p e.2)

private theorem mem_out {a n p : ℕ} {r : Rule} {i j : ℕ} :
    (i, j) ∈ edges a n p r ↔ ∃ x ∈ grid a n p, ∃ y ∈ grid a n p,
      code n p x = i ∧ code n p y = j ∧ i < j ∧ r x y := by
  simp only [edges, List.mem_map, Prod.exists, List.mem_filter, List.mem_product,
    decide_eq_true_eq, Prod.mk.injEq]
  grind

private theorem simple_edges (a n p : ℕ) (r : Rule) :
    SimpleEdgeList (a * n * p) (edges a n p r) := by
  constructor
  · have hn : (grid a n p).Nodup := (List.nodup_range.product List.nodup_range).product
      List.nodup_range
    apply List.Nodup.map_on _ ((hn.product hn).filter _)
    rintro ⟨x, y⟩ hx ⟨z, w⟩ hz h
    obtain ⟨hx, hy⟩ := List.mem_product.mp (List.mem_filter.mp hx).1
    obtain ⟨hz, hw⟩ := List.mem_product.mp (List.mem_filter.mp hz).1
    exact Prod.ext (code_inj hx hz (congrArg Prod.fst h)) (code_inj hy hw (congrArg Prod.snd h))
  · rintro ⟨i, j⟩ hij
    obtain ⟨x, hx, y, hy, rfl, rfl, lt, -⟩ := mem_out.mp hij
    exact ⟨(number a n p ⟨x, hx⟩).isLt, (number a n p ⟨y, hy⟩).isLt, lt.ne, fun h => by
      obtain ⟨_, _, _, _, _, _, h', _⟩ := mem_out.mp h
      exact lt.not_gt h'⟩

private def Selection (Φ : GraphProperty) (a n p K : ℕ) (r : Rule) : Prop :=
  ∃ l, K ≤ l ∧ ∃ f : Fin l → Point, Function.Injective f ∧ (∀ i, f i ∈ grid a n p) ∧
    ∃ G : SimpleGraph (Fin l), G.Connected ∧ Φ l G ∧ ∀ i j, i ≠ j → (G.Adj i j ↔ r (f i) (f j))

private noncomputable def output (a n p K : ℕ) (r : Rule) :=
  bitEncode (a * n * p, edges a n p r, K)

private theorem accept_output (Φ : GraphProperty) {a n p K : ℕ} {r : Rule}
    (hK : 0 < K) (hsize : K ≤ a * n * p) (hs : ∀ x y, r x y → r y x) :
    inducedConnectedSubgraphWithPropertyPiDec Φ (output a n p K r) = true ↔
      Selection Φ a n p K r := by
  let I := (a * n * p, edges a n p r, K)
  have hw : WellFormed I := ⟨simple_edges .., hK, hsize⟩
  let e := number a n p
  have adj (x y : {v // v ∈ grid a n p}) (hne : e x ≠ e y) :
      (Graph I).Adj (e x) (e y) ↔ r x y := by
    change (edgeGraph _ (edges a n p r)).Adj (e x) (e y) ↔ _
    rw [edgeGraph, fromRel_adj, and_iff_right hne, mem_out, mem_out]
    constructor
    · rintro (⟨v, hv, w, hw, h, h', -, H⟩ | ⟨w, hw, v, hv, h', h, -, H⟩) <;>
        rw [code_inj hv x.prop h, code_inj hw y.prop h'] at H
      · exact H
      · exact hs _ _ H
    · intro h
      rcases lt_or_gt_of_ne (mt Fin.ext hne) with lt | lt
      · exact .inl ⟨_, x.prop, _, y.prop, rfl, rfl, lt, h⟩
      · exact .inr ⟨_, y.prop, _, x.prop, rfl, rfl, lt, hs _ _ h⟩
  simp only [output, inducedConnectedSubgraphWithPropertyPiDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  rw [and_iff_right hw]
  constructor
  · rintro ⟨l, hl, f, hG, hΦ⟩
    refine ⟨l, hl, fun i => (e.symm (f i)).val,
      Subtype.val_injective.comp (e.symm.injective.comp f.injective),
      fun _ => Subtype.prop _, _, hG, hΦ, ?_⟩
    intro i j hij
    simpa only [e.apply_symm_apply, comap_adj] using
      adj (e.symm (f i)) (e.symm (f j)) (by simpa using hij)
  · rintro ⟨l, hl, f, hf, hm, G, hG, hΦ, ha⟩
    let g : Fin l ↪ Fin (a * n * p) := ⟨fun i => e ⟨f i, hm i⟩,
      fun _ _ h => hf (congrArg Subtype.val (e.injective h))⟩
    refine ⟨l, hl, g, ?_⟩
    have eq : (Graph I).comap g = G := by
      ext i j
      by_cases h : i = j
      · subst j; simp
      exact (adj ⟨_, hm i⟩ ⟨_, hm j⟩ (g.injective.ne h)).trans (ha i j h).symm
    change ((Graph I).comap g).Connected ∧ Φ l ((Graph I).comap g)
    rw [eq]
    exact ⟨hG, hΦ⟩

private theorem polyComp {n : Bits → ℕ} (hn : PolyCount n) {g : Bits → Bits}
    (hg : IsPolyTime g) : PolyCount (fun x => n (g x)) :=
  hg.comp (show IsPolyTime _ from hn)

private structure Small (v : Bits → Point) : Prop where
  row : PolyCount fun s => (v s).1.1
  col : PolyCount fun s => (v s).1.2
  label : PolyCount fun s => (v s).2

private theorem Small.comp {v : Bits → Point} (hv : Small v) {g : Bits → Bits}
    (hg : IsPolyTime g) : Small fun s => v (g s) :=
  ⟨polyComp hv.row hg, polyComp hv.col hg, polyComp hv.label hg⟩

private theorem Small.code {v : Bits → Point} (hv : Small v) {n p : Bits → ℕ}
    (hn : PolyCount n) (hp : PolyCount p) : PolyCount fun s => code (n s) (p s) (v s) :=
  hv.label.add (hp.mul (hv.col.add (hn.mul hv.row)))

private theorem flat_prod {α β : Type} (l : List α) (m : List β) (f : α × β → Bits) :
    (l ×ˢ m).flatMap f = l.flatMap (fun x => m.flatMap fun y => f (x, y)) := by
  change (l.flatMap fun x => m.map (Prod.mk x)).flatMap f = _
  simp only [List.flatMap_assoc, List.flatMap_map]

private theorem polyGrid {a n p : Bits → ℕ} (ha : PolyCount a) (hn : PolyCount n)
    (hp : PolyCount p) (f : Bits → Point → Bits)
    (h : ∀ (g : Bits → Bits) (v : Bits → Point), IsPolyTime g → Small v →
      IsPolyTime fun s => f (g s) (v s)) :
    IsPolyTime fun s => (grid (a s) (n s) (p s)).flatMap (f s) := by
  simp only [grid, flat_prod]
  apply polyFlatMapRange ha
  apply polyFlatMapRange (polyComp hn polyAfterFrame)
  apply polyFlatMapRange (polyComp hp (polyAfterFrame.comp polyAfterFrame))
  have hi := PolyCount.length polyFirstFrame
  exact h _ _ ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    ⟨polyComp hi (polyAfterFrame.comp polyAfterFrame), polyComp hi polyAfterFrame, hi⟩

private theorem encode_filter {α : Type} (l : List α) (b : α → Bool) (f : α → ℕ × ℕ) :
    bitEncode ((l.filter b).map f) =
      l.flatMap (fun x => if b x then delimit (bitEncode (f x)) else []) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : b a <;> simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte,
      List.flatMap_cons, List.nil_append, List.map_cons, ← ih]
    rfl

private theorem polyOutput {a n p K : Bits → ℕ} (ha : PolyCount a) (hn : PolyCount n)
    (hp : PolyCount p) (hK : PolyCount K) {r : Bits → Rule}
    (hr : ∀ (g : Bits → Bits) (x y : Bits → Point), IsPolyTime g → Small x → Small y →
      Test fun s => r (g s) (x s) (y s)) :
    IsPolyTime fun s => output (a s) (n s) (p s) (K s) (r s) := by
  suffices he : IsPolyTime fun s => bitEncode (edges (a s) (n s) (p s) (r s)) from
    polyPack ((ha.mul hn).mul hp).binary (polyPack he hK.binary)
  classical
  simp only [edges, encode_filter, flat_prod, decide_eq_true_eq]
  apply polyGrid ha hn hp
  intro g x hg hx
  apply polyGrid (polyComp ha hg) (polyComp hn hg) (polyComp hp hg)
  intro f y hf hy
  have hg' := hf.comp hg
  have h₁ := (hx.comp hf).code (polyComp hn hg') (polyComp hp hg')
  have h₂ := hy.code (polyComp hn hg') (polyComp hp hg')
  exact ((smaller h₁ h₂).and (hr _ _ _ hg' (hx.comp hf) hy)).branch
    ((polyPack h₁.binary h₂.binary).comp StreamScan.polyDelimit) (polyConst [])

/-! ### The common CLIQUE input and its boundary cases -/

private def HasClique (n k : ℕ) (e : Bits) : Prop :=
  ∃ s : Finset ℕ, (∀ i ∈ s, i < n) ∧ s.card = k ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → joined e i j

private theorem clique_iff {n k : ℕ} {b : Bits} (hb : b.length = (pairs n).length) :
    (∃ s, (toGraph n b).IsNClique k s) ↔ HasClique n k (bitEncode (edgesOfBits n b)) := by
  rw [exists_natClique_iff]
  constructor
  · rintro ⟨s, hs, hc, h⟩
    refine ⟨s, hs, hc, fun i hi j hj hij => ?_⟩
    simp only [joined, occurs_iff]
    rcases lt_or_gt_of_ne hij with lt | lt
    · exact .inl ((mem_edges hb lt (hs j hj)).mpr (h _ hi _ hj lt))
    · exact .inr ((mem_edges hb lt (hs i hi)).mpr (h _ hj _ hi lt))
  · rintro ⟨s, hs, hc, h⟩
    refine ⟨s, hs, hc, fun i hi j hj lt => (mem_edges hb lt (hs _ hj)).mp ?_⟩
    have he := h i hi j hj lt.ne
    simp only [joined, occurs_iff] at he
    exact he.resolve_right fun h' => lt.not_gt (edge_increasing h').1

private theorem restrict_good {Φ : GraphProperty} (her : IsHereditary Φ) {l h : ℕ}
    {G : SimpleGraph (Fin l)} (good : Φ l G) (H : SimpleGraph (Fin h))
    (f : Fin h → Fin l) (inj : Function.Injective f)
    (adj : ∀ i j, i ≠ j → (G.Adj (f i) (f j) ↔ H.Adj i j)) : Φ h H := by
  have eq : G.comap (⟨f, inj⟩ : Fin h ↪ Fin l) = H := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    exact adj i j hij
  rw [← eq]
  exact her _ _ good

private def yes := bitEncode ((1, [], 1) : InducedSubgraphWithPropertyPiInstance)

private theorem accept_yes {Φ : GraphProperty} (her : IsHereditary Φ)
    (nt : IsConnectedNontrivial Φ) : inducedConnectedSubgraphWithPropertyPiDec Φ yes = true := by
  obtain ⟨n, hn, G, -, hG⟩ := nt.1 1
  simp only [yes, inducedConnectedSubgraphWithPropertyPiDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨by simp, by simp⟩, by decide, le_rfl⟩, 1, le_rfl, Function.Embedding.refl _, ?_, ?_⟩
  · exact Connected.of_isUniversal (IsUniversal.of_subsingleton (v := (0 : Fin 1)))
  · exact restrict_good her hG _ (Fin.castLE hn) (Fin.castLE_injective hn)
      fun _ _ h => (h (Subsingleton.elim ..)).elim

-- Clamp the binary fields to the input length before using them as loop bounds. On a
-- valid word they came from unary fields, so this changes neither number.
private def fieldCount (w x : Bits) := min (decodeNat w) x.length

private theorem polyField {w : Bits → Bits} (hw : IsPolyTime w) :
    PolyCount fun x => fieldCount (w x) x := by
  have idp : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have h := PolyCount.length (((polyPack hw idp).comp isPolyTime_clampedUnary).comp polyTail)
  simpa [Function.comp_def, clampedUnary, fieldCount] using h

private abbrev Build := ℕ → ℕ → Bits → Bits

private def Efficient (build : Build) := ∀ {n k : Bits → ℕ} {e : Bits → Bits},
  PolyCount n → PolyCount k → IsPolyTime e → IsPolyTime fun s => build (n s) (k s) (e s)

private def convert (build : Build) (x : Bits) :=
  let y := cliqueToDensest x
  let n := fieldCount (firstFrame y) x
  let k := fieldCount (firstFrame (afterFrame (afterFrame y))) x
  if y.isEmpty then [] else if n < k then [] else if k = 0 then yes
    else build n k (firstFrame (afterFrame y))

private theorem polyConvert {build : Build} (h : Efficient build) : IsPolyTime (convert build) := by
  have hy := isPolyTime_cliqueToDensest
  have hn := polyField (hy.comp polyFirstFrame)
  have hk := polyField (((hy.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame)
  exact polyIte (hy.comp polyIsEmpty) (polyConst []) ((smaller hn hk).branch (polyConst [])
    ((same hk (.const 0)).branch (polyConst yes) (h hn hk ((hy.comp polyAfterFrame).comp
      polyFirstFrame))))

private theorem convert_eq {n k : ℕ} {b : Bits} (hb : b.length = (pairs n).length)
    (build : Build) : convert build (encodeKG k n b) =
      if n < k then [] else if k = 0 then yes else build n k (bitEncode (edgesOfBits n b)) := by
  have hn : n ≤ (encodeKG k n b).length := by simp [encodeKG]; omega
  have hk : k ≤ (encodeKG k n b).length := by simp [encodeKG]
  have h : bitEncode (n, edgesOfBits n b, k, k.choose 2) =
      delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n b)) ++
        (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := rfl
  have hne (w v : Bits) : (delimit w ++ v).isEmpty = false := by
    cases w <;> rfl
  simp only [convert, cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte, h, hne,
    Bool.false_eq_true, fieldCount, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
    min_eq_left hn, min_eq_left hk]

private theorem reduction {Φ : GraphProperty} (her : IsHereditary Φ)
    (nt : IsConnectedNontrivial Φ) {build : Build} (poly : Efficient build)
    (correct : ∀ n k e, 0 < k → k ≤ n →
      (inducedConnectedSubgraphWithPropertyPiDec Φ (build n k e) = true ↔ HasClique n k e)) :
    Cslib.Complexity.PolyManyOneRed cliqueDec (inducedConnectedSubgraphWithPropertyPiDec Φ) := by
  refine ⟨convert build, polyConvert poly, fun x => ?_⟩
  have bad (h : cliqueToDensest x = []) :
      inducedConnectedSubgraphWithPropertyPiDec Φ (convert build x) = false := by
    rw [convert, h]; rfl
  cases hx : decodeKG x with
  | none => rw [bad (by simp [cliqueToDensest, hx])]; exact kgDec_of_decodeKG_eq_none hx
  | some v =>
    obtain ⟨k, n, b⟩ := v
    rw [decodeKG_eq_some_iff] at hx
    subst x
    apply Bool.eq_iff_iff.mpr
    rw [cliqueDec, kgDec_encodeKG_eq_true]
    by_cases hb : b.length = (pairs n).length
    · rw [and_iff_right hb, clique_iff hb, convert_eq hb]
      split
      next h =>
        change _ ↔ false = true
        rw [Bool.false_eq_true, iff_false]
        rintro ⟨s, hs, hc, -⟩
        have := card_le_card (show s ⊆ range n from fun i hi => mem_range.mpr (hs i hi))
        rw [card_range] at this
        omega
      next h =>
        split
        next hk =>
          simp only [accept_yes her nt, iff_true]
          exact ⟨∅, by simp, hk.symm, by simp⟩
        next hk => exact (correct _ _ _ (by omega) (by omega)).symm
    · simp [hb, bad (by simp [cliqueToDensest, hb])]

/-! ### Counting groups that retain many labels -/

private def fiber {l : ℕ} (f : Fin l → Point) (g : Group) :=
  univ.filter fun i => (f i).1 = g

private def pool {l : ℕ} (f : Fin l → Point) (g : Group) :=
  (fiber f g).image fun i => (f i).2

private theorem in_pool {l : ℕ} {f : Fin l → Point} {g : Group} {t : ℕ} :
    t ∈ pool f g ↔ ∃ i, f i = (g, t) := by simp [pool, fiber, Prod.ext_iff]

private theorem pool_sub {a n p l : ℕ} {f : Fin l → Point} (hm : ∀ i, f i ∈ grid a n p)
    (g : Group) : pool f g ⊆ range p := by
  intro t ht
  obtain ⟨i, hi⟩ := in_pool.mp ht
  have h := (in_grid.mp (hm i)).2
  rw [hi] at h
  exact mem_range.mpr h

private theorem pool_card {l : ℕ} {f : Fin l → Point} (hf : Function.Injective f) (g : Group) :
    (pool f g).card = (fiber f g).card := by
  apply card_image_of_injOn
  intro i hi j hj h
  exact hf (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) h)

-- Even all the light groups together cannot make up for one missing heavy group.
private theorem heavy {a n p l K t : ℕ} {f : Fin l → Point} (hf : Function.Injective f)
    (hm : ∀ i, f i ∈ grid a n p) (hl : K * p ≤ l) (ht : a * n * t < p) :
    ∃ H ⊆ range a ×ˢ range n, K ≤ H.card ∧ ∀ g ∈ H, t < (pool f g).card := by
  let U := range a ×ˢ range n
  let b (g : Group) := t < (pool f g).card
  refine ⟨U.filter b, filter_subset _ _, ?_, fun _ h => (mem_filter.mp h).2⟩
  have total : ∑ g ∈ U, (pool f g).card = l := by
    simp_rw [pool_card hf, fiber]
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem, card_univ, Fintype.card_fin]
    intro i _
    simpa [U] using (in_grid.mp (hm i)).1
  have h₁ : ∑ g ∈ U.filter b, (pool f g).card ≤ (U.filter b).card * p := by
    simpa using sum_le_sum (s := U.filter b) (fun g _ =>
      (card_le_card (pool_sub hm g)).trans (card_range p).le)
  have h₂ : ∑ g ∈ U.filter (fun g => ¬ b g), (pool f g).card ≤ a * n * t := by
    refine (sum_le_sum (g := fun _ => t) (fun g h => not_lt.mp (mem_filter.mp h).2)).trans ?_
    simpa [U, b] using Nat.mul_le_mul_right t (card_filter_le U fun g => ¬ b g)
  rw [← sum_filter_add_sum_filter_not U b] at total
  by_contra! h
  have := Nat.mul_le_mul_right p h
  rw [Nat.succ_mul] at this
  exact this.not_gt ((hl.trans (total.symm.le.trans (Nat.add_le_add h₁ h₂))).trans_lt
    (Nat.add_lt_add_left ht _))

private theorem clique_of_groups {n k : ℕ} {e : Bits} (H : Finset Group) (hc : k ≤ H.card)
    (hn : ∀ g ∈ H, g.2 < n)
    (h : ∀ g ∈ H, ∀ w ∈ H, g ≠ w → g.2 ≠ w.2 ∧ joined e g.2 w.2) : HasClique n k e := by
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq hc
  refine ⟨T.image Prod.snd, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hi
    exact hn _ (hT hg)
  · rw [card_image_of_injOn, ht]
    exact fun g hg w hw he => by_contra fun hne => (h g (hT hg) w (hT hw) hne).1 he
  · intro i hi j hj hij
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hi
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hj
    exact (h g (hT hg) w (hT hw) (mt (congrArg Prod.snd) hij)).2

/-! ### The bounded-degree construction -/

private def Bounded (Φ : GraphProperty) (D : ℕ) :=
  ∀ {l} (G : SimpleGraph (Fin l)), Φ l G → ∀ v (s : Finset (Fin l)),
    (∀ i ∈ s, G.Adj v i) → s.card ≤ D

private def position (p : ℕ) (v : Point) := v.2 + p * v.1.1

-- Each layer has a block per input vertex. Consecutive positions give the path edges;
-- incompatible blocks are joined completely, so two large blocks must be compatible.
private def pathRule (p : ℕ) (e : Bits) (x y : Point) : Prop :=
  position p x + 1 = position p y ∨ position p y + 1 = position p x ∨
    (¬(x.1.1 = y.1.1 ∧ x.1.2 = y.1.2)) ∧ (x.1.2 = y.1.2 ∨ ¬joined e x.1.2 y.1.2)

private theorem path_symm (p : ℕ) (e : Bits) (x y : Point) :
    pathRule p e x y → pathRule p e y x := by
  unfold pathRule joined
  tauto

private noncomputable def paths (D : ℕ) : Build := fun n k e =>
  let p := k * n * D + 1
  output k n p (k * p) (pathRule p e)

private theorem polyPaths (D : ℕ) : Efficient (paths D) := by
  intro n k e hn hk he
  have hp := ((hk.mul hn).mul (.const D)).add (.const 1)
  apply polyOutput hk hn hp (hk.mul hp)
  intro g x y hg hx hy
  have hp' := polyComp hp hg
  have u := hx.label.add (hp'.mul hx.row)
  have v := hy.label.add (hp'.mul hy.row)
  have eq := same hx.col hy.col
  exact (same (u.add (.const 1)) v).or ((same (v.add (.const 1)) u).or
    (((same hx.row hy.row).and eq).not.and (eq.or (testJoined (hg.comp he) hx.col hy.col).not)))

private theorem select_path {Φ : GraphProperty} (good : ∀ l, Φ l (pathGraph l))
    {n k p : ℕ} {e : Bits} (hk : 0 < k) (hp : 0 < p) (hc : HasClique n k e) :
    Selection Φ k n p (k * p) (pathRule p e) := by
  obtain ⟨s, hs, hcard, h⟩ := hc
  let c := s.orderEmbOfFin hcard
  have mem (i) : c i ∈ s := s.orderEmbOfFin_mem hcard i
  let d : Fin (k * p) ≃ Fin k × Fin p := finProdFinEquiv.symm
  let f := fun i => (((d i).1.val, c (d i).1), (d i).2.val)
  have pos (i) : position p (f i) = i.val := congrArg Fin.val (d.symm_apply_apply i)
  have inj : Function.Injective f := fun i j h => Fin.ext
    ((pos i).symm.trans ((congrArg (position p) h).trans (pos j)))
  refine ⟨_, le_rfl, f, inj, fun i => in_grid.mpr ⟨⟨(d i).1.isLt, hs _ (mem _)⟩, (d i).2.isLt⟩,
    _, connected_pathGraph.mpr (Nat.mul_pos hk hp).ne', good _, ?_⟩
  intro i j _
  rw [pathGraph_adj, pathRule, pos, pos]
  by_cases he : (d i).1 = (d j).1
  · simp [f, he]
  · have ne := c.injective.ne he
    have hj := h _ (mem _) _ (mem _) ne
    simp only [f, ne, hj, not_true_eq_false, or_self, and_false, or_false]

private theorem clique_of_path {Φ : GraphProperty} {D : ℕ} (bound : Bounded Φ D)
    {n k p : ℕ} {e : Bits} (hp : k * n * D < p)
    (sel : Selection Φ k n p (k * p) (pathRule p e)) : HasClique n k e := by
  obtain ⟨l, hl, f, hf, hm, G, -, good, ha⟩ := sel
  obtain ⟨H, hH, hc, big⟩ := heavy hf hm hl hp
  refine clique_of_groups H hc (fun _ h => mem_range.mp (mem_product.mp (hH h)).2) ?_
  intro g hg w hw ne
  by_contra! h
  have bad : g.2 = w.2 ∨ ¬ joined e g.2 w.2 := or_iff_not_imp_left.mpr h
  have hi : 0 < (fiber f g).card := by
    rw [← pool_card hf]
    exact (Nat.zero_le D).trans_lt (big g hg)
  obtain ⟨i, hi⟩ := card_pos.mp hi
  have hgi := (mem_filter.mp hi).2
  apply (big w hw).not_ge
  rw [pool_card hf]
  apply bound G good i
  intro j hj
  have hwj := (mem_filter.mp hj).2
  have hij : i ≠ j := fun h => ne (hgi.symm.trans (h ▸ hwj))
  apply (ha _ _ hij).mpr
  right; right
  rw [hgi, hwj]
  exact ⟨fun he => ne (Prod.ext he.1 he.2), bad⟩

private theorem path_reduction {Φ : GraphProperty} (her : IsHereditary Φ)
    (nt : IsConnectedNontrivial Φ) {D : ℕ} (bound : Bounded Φ D)
    (good : ∀ l, Φ l (pathGraph l)) :
    Cslib.Complexity.PolyManyOneRed cliqueDec (inducedConnectedSubgraphWithPropertyPiDec Φ) := by
  apply reduction her nt (polyPaths D)
  intro n k e hk hkn
  have hp : 0 < k * n * D + 1 := by omega
  rw [paths, accept_output Φ (Nat.mul_pos hk hp)
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (hk.trans_le hkn))) (path_symm _ e)]
  exact ⟨clique_of_path bound (Nat.lt_succ_self _), select_path good hk hp⟩

-- A uniform degree bound turns large connected examples into long induced paths.
private theorem ball_bound {Φ : GraphProperty} {D l : ℕ} (bound : Bounded Φ D)
    {G : SimpleGraph (Fin l)} (good : Φ l G) (conn : G.Connected) (v : Fin l) (t : ℕ) :
    (univ.filter fun w => G.dist v w ≤ t).card ≤ (D + 1) ^ t := by
  classical
  induction t with
  | zero =>
    rw [pow_zero, ← card_singleton v]
    apply card_le_card
    intro w hw
    exact mem_singleton.mpr (conn.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero
      (mem_filter.mp hw).2)).symm
  | succ t ih =>
    let U := univ.filter fun w => G.dist v w ≤ t
    let N := fun w => insert w (univ.filter (G.Adj w))
    have size (w) (_ : w ∈ U) : (N w).card ≤ D + 1 :=
      (card_insert_le ..).trans (Nat.add_le_add_right
        (bound _ good w _ (fun _ h => (mem_filter.mp h).2)) 1)
    rw [pow_succ]
    refine (card_le_card ?_).trans ((card_biUnion_le_card_mul U N _ size).trans
      (Nat.mul_le_mul_right _ ih))
    intro w hw
    have h := (mem_filter.mp hw).2
    by_cases ht : G.dist v w ≤ t
    · exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, ht⟩, mem_insert_self ..⟩
    obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist v w
    have eq : p.length = t + 1 := by omega
    have d := dist_le (p.take t)
    rw [Walk.take_length, inf_eq_left.mpr (by omega)] at d
    have adj := p.adj_getVert_succ (i := t) (by omega)
    rw [← eq, Walk.getVert_length] at adj
    exact mem_biUnion.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, d⟩,
      mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, adj⟩)⟩

private theorem all_paths {Φ : GraphProperty} (her : IsHereditary Φ)
    (nt : IsConnectedNontrivial Φ) {D : ℕ} (bound : Bounded Φ D) (t : ℕ) :
    Φ t (pathGraph t) := by
  obtain ⟨l, hl, G, conn, good⟩ := nt.1 ((D + 1) ^ t + 1)
  obtain ⟨v⟩ := conn.nonempty
  have far : ∃ w, t < G.dist v w := by
    by_contra! h
    have hb := ball_bound bound good conn v t
    rw [filter_true_of_mem (fun w _ => h w), card_univ, Fintype.card_fin] at hb
    omega
  obtain ⟨w, hw⟩ := far
  obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist v w
  have d (i : Fin t) : G.dist v (p.getVert i.val) = i.val := by
    have h₁ := dist_le (p.take i.val)
    have h₂ := dist_le (p.drop i.val)
    rw [Walk.take_length, inf_eq_left.mpr (by omega)] at h₁
    rw [Walk.drop_length] at h₂
    have h₃ := conn.dist_triangle (u := v) (v := p.getVert i.val) (w := w)
    omega
  refine restrict_good her good _ (fun i => p.getVert i.val) ?_ ?_
  · exact fun i j h => Fin.ext ((d i).symm.trans ((congrArg (G.dist v) h).trans (d j)))
  intro i j hij
  rw [pathGraph_adj]
  constructor
  · intro adj
    have h₁ := conn.dist_triangle (u := v) (v := p.getVert i.val) (w := p.getVert j.val)
    have h₂ := conn.dist_triangle (u := v) (v := p.getVert j.val) (w := p.getVert i.val)
    rw [d, d, dist_eq_one_iff_adj.mpr adj] at h₁
    rw [d, d, dist_eq_one_iff_adj.mpr adj.symm] at h₂
    omega
  · rintro (eq | eq)
    · rw [← eq]; exact p.adj_getVert_succ (by omega)
    · rw [← eq]; exact (p.adj_getVert_succ (by omega)).symm

/-! ### The dichotomy at a universal vertex -/

-- Color all vertices except the center. Each class must be independent (b = false)
-- or complete (b = true). The center's color is arbitrary and never tested.
private def Classes {l : ℕ} (b : Bool) (r : ℕ) (G : SimpleGraph (Fin l)) (v : Fin l) :=
  ∃ c : Fin l → Fin r, ∀ i j, i ≠ j → i ≠ v → j ≠ v → c i = c j → (G.Adj i j ↔ b = true)

private def Bad (Φ : GraphProperty) (b : Bool) (r : ℕ) :=
  ∃ l, ∃ G : SimpleGraph (Fin l), ¬Φ l G ∧ ∃ v, G.IsUniversal v ∧ Classes b r G v

-- Adjoin a center to a forbidden graph. Heredity forbids the resulting graph as well.
private theorem obstruction {Φ : GraphProperty} (her : IsHereditary Φ)
    (nt : IsConnectedNontrivial Φ) (b : Bool) : ∃ m, Bad Φ b (m + 1) := by
  obtain ⟨n, G, -, hG⟩ := nt.2
  let H : SimpleGraph (Fin (n + 1)) := fromRel fun i j =>
    i = 0 ∨ j = 0 ∨ ∃ x y, i = Fin.succ x ∧ j = Fin.succ y ∧ G.Adj x y
  refine ⟨n, n + 1, H, ?_, 0, ?_, id, fun i j hij _ _ h => (hij h).elim⟩
  · intro h
    apply hG
    refine restrict_good her h G Fin.succ (Fin.succ_injective n) ?_
    intro i j ne
    simp [H, fromRel_adj, ne, adj_comm (u := j) (v := i)]
  · intro w hw
    exact (fromRel_adj ..).mpr ⟨hw, .inl (.inl rfl)⟩

private theorem threshold {Φ : GraphProperty} (her : IsHereditary Φ)
    (nt : IsConnectedNontrivial Φ) {b : Bool} (small : ¬Bad Φ b 1) :
    ∃ m, ¬Bad Φ b (m + 1) ∧ Bad Φ b (m + 2) := by
  classical
  have h := obstruction her nt b
  have hb := Nat.find_spec h
  cases e : Nat.find h with
  | zero => rw [e] at hb; contradiction
  | succ m =>
    rw [e] at hb
    exact ⟨m, Nat.find_min h (by omega : m < Nat.find h), hb⟩

private theorem forbid_extension {Φ : GraphProperty} (her : IsHereditary Φ)
    {l h : ℕ} {G : SimpleGraph (Fin l)} (good : Φ l G) {x : Fin l}
    {H : SimpleGraph (Fin h)} (bad : ¬Φ h H) {v : Fin h} (hv : H.IsUniversal v)
    (f : Fin h → Fin l) (hf : Function.Injective f) (hn : ∀ i, G.Adj x (f i))
    (hadj : ∀ i j, i ≠ j → i ≠ v → j ≠ v → (G.Adj (f i) (f j) ↔ H.Adj i j)) : False := by
  let g := fun i => if i = v then x else f i
  apply bad
  refine restrict_good her good _ g ?_ ?_
  · intro i j h
    by_cases hi : i = v <;> by_cases hj : j = v <;> simp only [g, hi, hj, ↓reduceIte] at h
    · exact hi.trans hj.symm
    · exact ((hn j).ne h).elim
    · exact ((hn i).ne h.symm).elim
    · exact hf h
  · intro i j ne
    by_cases hi : i = v
    · subst i; simp [g, ne.symm, hn, hv ne]
    by_cases hj : j = v
    · subst j; simp [g, hi, (hn i).symm, (hv ne.symm).symm]
    simpa only [g, ite_eq_right hi, ite_eq_right hj] using hadj i j ne hi hj

-- A homogeneous set of neighbors, together with their common neighbor, realizes
-- any one-class obstruction of the corresponding type.
private theorem no_homogeneous {Φ : GraphProperty} (her : IsHereditary Φ)
    {l h : ℕ} {G : SimpleGraph (Fin l)} (good : Φ l G) {x : Fin l} {b : Bool}
    {H : SimpleGraph (Fin h)} (bad : ¬Φ h H) {v : Fin h} (hv : H.IsUniversal v)
    (hc : Classes b 1 H v) (f : Fin h → Fin l) (hf : Function.Injective f)
    (hn : ∀ i, G.Adj x (f i)) (hadj : ∀ i j, i ≠ j → (G.Adj (f i) (f j) ↔ b = true)) : False := by
  obtain ⟨c, hc⟩ := hc
  exact forbid_extension her good bad hv f hf hn fun i j ne hi hj =>
    (hadj i j ne).trans (hc i j ne hi hj (Subsingleton.elim ..)).symm

private theorem degree_bound {Φ : GraphProperty} (her : IsHereditary Φ)
    (both : ∀ b, Bad Φ b 1) : ∃ D, Bounded Φ D := by
  obtain ⟨a, A, ha, u, hu, ca⟩ := both true
  obtain ⟨b, B, hb, v, hv, cb⟩ := both false
  obtain ⟨D, hD⟩ := MathlibExt.Combinatorics.RamseyErdosLowerBound.exists_classicalRamsey a b
  refine ⟨D, ?_⟩
  intro l G good x s hs
  by_contra! h
  let f : Fin D → Fin l := fun i => s.orderEmbOfFin rfl (Fin.castLE h.le i)
  have hf : Function.Injective f := (s.orderEmbOfFin rfl).injective.comp (Fin.castLE_injective h.le)
  have hn (i) : G.Adj x (f i) := hs _ (s.orderEmbOfFin_mem rfl _)
  rcases hD (G.comap f) with hA | hB
  · obtain ⟨e⟩ := hA
    exact no_homogeneous her good ha hu ca (f ∘ e) (hf.comp e.injective) (fun _ => hn _)
      fun i j hij => iff_of_true (e.toHom.map_adj (show (completeGraph _).Adj i j from hij)) rfl
  · obtain ⟨e⟩ := hB
    refine no_homogeneous her good hb hv cb (f ∘ e) (hf.comp e.injective) (fun _ => hn _) ?_
    intro i j hij
    exact iff_of_false (e.toHom.map_adj (show (completeGraph _).Adj i j from hij)).2 (by decide)

/-! ### The construction with a universal vertex -/

-- Row zero represents the input, rows 1 through m enforce the other colors,
-- and row m + 1 supplies padding. Its first vertex is the center.
private def apex (m : ℕ) : Point := ((m + 1, 0), 0)

private def clash (e : Bits) (g w : Group) :=
  ¬g.1 = w.1 ∨ g.1 = 0 ∧ w.1 = 0 ∧ ¬g.2 = w.2 ∧ ¬joined e g.2 w.2

private def changeSide (b : Bool) (P : Prop) : Prop := if b then ¬P else P

private def denseRule (b : Bool) (m : ℕ) (e : Bits) (x y : Point) : Prop :=
  x = apex m ∨ y = apex m ∨ changeSide b (x.1.1 < m + 1 ∧ y.1.1 < m + 1 ∧
    clash e x.1 y.1 ∧ wal x.2 y.2 = 1)

private theorem clash_symm (e : Bits) (x y : Group) : clash e x y ↔ clash e y x := by
  unfold clash joined
  grind

private theorem dense_symm (b : Bool) (m : ℕ) (e : Bits) (x y : Point) :
    denseRule b m e x y → denseRule b m e y x := by
  rw [denseRule, denseRule, wal_swap x.2 y.2, clash_symm e x.1 y.1]
  unfold changeSide
  split <;> tauto

private def scale (m h n : ℕ) := ((m + 2) * n + 1) * (8 ^ h * 4)

private noncomputable def dense (b : Bool) (m h : ℕ) : Build := fun n k e =>
  let p := scale m h n ^ 4
  output (m + 2) n p (((m + 1) * n + k) * p) (denseRule b m e)

private theorem isCenter {x : Bits → Point} (hx : Small x) (m : ℕ) :
    Test fun s => x s = apex m := by
  simp only [apex, Prod.ext_iff]
  exact ((same hx.row (.const _)).and (same hx.col (.const _))).and (same hx.label (.const _))

private theorem polyDense (b : Bool) (m h : ℕ) : Efficient (dense b m h) := by
  intro n k e hn hk he
  have q := (((PolyCount.const (m + 2)).mul hn).add (.const 1)).mul (.const (8 ^ h * 4))
  have hp : PolyCount fun s => scale m h (n s) ^ 4 := by
    simp only [show 4 = 2 + 2 by rfl, pow_add, sq]
    exact (q.mul q).mul (q.mul q)
  apply polyOutput (.const _) hn hp ((((PolyCount.const (m + 1)).mul hn).add hk).mul hp)
  intro g x y hg hx hy
  have hc : Test fun s => clash (e (g s)) (x s).1 (y s).1 :=
    (same hx.row hy.row).not.or ((same hx.row (.const 0)).and ((same hy.row (.const 0)).and
      ((same hx.col hy.col).not.and (testJoined (hg.comp he) hx.col hy.col).not)))
  have ht := (smaller hx.row (.const (m + 1))).and ((smaller hy.row (.const (m + 1))).and
    (hc.and (positiveSign hx.label hy.label)))
  apply (isCenter hx m).or
  apply (isCenter hy m).or
  cases b
  · exact ht
  · exact ht.not

-- Keep every nonzero row, and the clique groups in row zero. Active rows give
-- m + 1 classes. The unused padding can be assigned any class.
private theorem select_dense {Φ : GraphProperty} {b : Bool} {m n k p : ℕ} {e : Bits}
    (small : ¬Bad Φ b (m + 1)) (hn : 0 < n) (hp : 0 < p) (hc : HasClique n k e) :
    Selection Φ (m + 2) n p (((m + 1) * n + k) * p) (denseRule b m e) := by
  obtain ⟨s, hs, sc, cl⟩ := hc
  let U := ((range (m + 2)).erase 0 ×ˢ range n) ∪ ({0} ×ˢ s)
  let T := U ×ˢ range p
  have count : T.card = ((m + 1) * n + k) * p := by
    have hd : Disjoint ((range (m + 2)).erase 0 ×ˢ range n) ({0} ×ˢ s) := by
      rw [Finset.disjoint_left]
      intro g hg hg'
      exact (mem_erase.mp (mem_product.mp hg).1).1 (mem_singleton.mp (mem_product.mp hg').1)
    unfold T U
    rw [card_product, card_union_of_disjoint hd, card_product, card_product,
      card_erase_of_mem (mem_range.mpr (by omega)), card_range, card_range, card_range,
      card_singleton, one_mul, sc, show m + 2 - 1 = m + 1 by omega]
  let f : Fin T.card → Point := fun i => (T.equivFin.symm i).val
  have inj : Function.Injective f := Subtype.val_injective.comp T.equivFin.symm.injective
  have mem (i) : f i ∈ T := (T.equivFin.symm i).prop
  have vars (i) (hi : (f i).1.1 = 0) : (f i).1.2 ∈ s := by
    rcases mem_union.mp (mem_product.mp (mem i)).1 with h | h
    · exact ((mem_erase.mp (mem_product.mp h).1).1 hi).elim
    · exact (mem_product.mp h).2
  have inside (i) : f i ∈ grid (m + 2) n p := by
    obtain ⟨hg, ht⟩ := mem_product.mp (mem i)
    refine in_grid.mpr ⟨?_, mem_range.mp ht⟩
    rcases mem_union.mp hg with h | h
    · exact ⟨mem_range.mp (mem_erase.mp (mem_product.mp h).1).2,
        mem_range.mp (mem_product.mp h).2⟩
    · rw [mem_singleton.mp (mem_product.mp h).1]
      exact ⟨by omega, hs _ (mem_product.mp h).2⟩
  have center : apex m ∈ T := by simp [apex, T, U, hn, hp]
  let v := T.equivFin ⟨apex m, center⟩
  have fv : f v = apex m := by simp [f, v]
  let G := fromRel fun i j => denseRule b m e (f i) (f j)
  have adj (i j) (ne : i ≠ j) : G.Adj i j ↔ denseRule b m e (f i) (f j) := by
    unfold G
    rw [fromRel_adj, and_iff_right ne]
    exact or_iff_left_of_imp (dense_symm b m e _ _)
  have hv : G.IsUniversal v := fun j ne => (adj v j ne).mpr (.inl fv)
  refine ⟨_, count.ge, f, inj, inside, G, Connected.of_isUniversal hv, ?_, adj⟩
  by_contra h
  let c := fun i => if h : (f i).1.1 < m + 1 then (⟨_, h⟩ : Fin (m + 1)) else 0
  apply small
  refine ⟨_, G, h, v, hv, c, ?_⟩
  intro i j ne hi hj he
  have off : ¬((f i).1.1 < m + 1 ∧ (f j).1.1 < m + 1 ∧
      clash e (f i).1 (f j).1 ∧ wal (f i).2 (f j).2 = 1) := by
    rintro ⟨li, lj, hcl, -⟩
    have eq : (f i).1.1 = (f j).1.1 := by
      simpa only [c, dite_eq_left li, dite_eq_left lj] using congrArg Fin.val he
    obtain ⟨zi, zj, neq, absent⟩ := hcl.resolve_left (not_not.mpr eq)
    exact absent (cl _ (vars i zi) _ (vars j zj) neq)
  have ni : f i ≠ apex m := by rw [← fv]; exact inj.ne hi
  have nj : f j ≠ apex m := by rw [← fv]; exact inj.ne hj
  rw [adj _ _ ne, denseRule]
  simp only [ni, nj, off, false_or]
  cases b <;> simp [changeSide]

-- Since at most n groups are available in any other row, every row supplies at
-- least k heavy groups, including the padding row.
private theorem row_count {m n k : ℕ} {H : Finset Group} (sub : H ⊆ range (m + 2) ×ˢ range n)
    (hc : (m + 1) * n + k ≤ H.card) (a : ℕ) (ha : a < m + 2) :
    k ≤ (H.filter (fun g => g.1 = a)).card := by
  have rest : H.filter (fun g => ¬g.1 = a) ⊆ (range (m + 2)).erase a ×ˢ range n := by
    intro g hg
    obtain ⟨hm, ne⟩ := mem_filter.mp hg
    obtain ⟨hx, hy⟩ := mem_product.mp (sub hm)
    exact mem_product.mpr ⟨mem_erase.mpr ⟨ne, hx⟩, hy⟩
  have h := card_le_card rest
  rw [card_product, card_erase_of_mem (mem_range.mpr ha), card_range, card_range] at h
  change _ ≤ (m + 1) * n at h
  have ht := card_filter_add_card_filter_not (s := H) (fun g => g.1 = a)
  omega

private theorem common_neighbor {b : Bool} {m l : ℕ} {e : Bits} {f : Fin l → Point}
    {G : SimpleGraph (Fin l)} (conn : G.Connected)
    (adj : ∀ i j, i ≠ j → (G.Adj i j ↔ denseRule b m e (f i) (f j)))
    (pad : ∃ i, (f i).1.1 = m + 1) (hl : 1 < l) :
    ∃ x, ∀ i, (f i).1.1 < m + 1 → G.Adj x i := by
  have center (x) (hx : f x = apex m) (i) (hi : (f i).1.1 < m + 1) : G.Adj x i := by
    have ne : x ≠ i := by rintro rfl; simp [hx, apex] at hi
    exact (adj x i ne).mpr (.inl hx)
  obtain ⟨x, hx⟩ := pad
  cases b
  · have : Nontrivial (Fin l) := Fin.nontrivial_iff_two_le.mpr hl
    obtain ⟨y, hy⟩ := conn.preconnected.exists_adj_of_nontrivial x
    rcases (adj x y hy.ne).mp hy with h | h | h
    · exact ⟨x, center x h⟩
    · exact ⟨y, center y h⟩
    · exact ((lt_irrefl _) (hx ▸ h.1 : m + 1 < m + 1)).elim
  · refine ⟨x, fun i hi => (adj _ _ ?_).mpr (.inr (.inr ?_))⟩
    · rintro rfl; omega
    · exact fun h => (show ¬(f x).1.1 < m + 1 by omega) h.1

-- Two conflicting groups from the first row give two colors. For each remaining
-- color take one heavy group from its own row.
private theorem color_groups {m : ℕ} {e : Bits} {H : Finset Group}
    (row : ∀ a, a < m + 2 → ∃ g ∈ H, g.1 = a)
    {x y : Group} (hx : x ∈ H) (hy : y ∈ H) (zx : x.1 = 0) (zy : y.1 = 0)
    (ne : x.2 ≠ y.2) (bad : ¬joined e x.2 y.2) :
    ∃ g : Fin (m + 2) → Group, (∀ i, g i ∈ H) ∧ (∀ i, (g i).1 < m + 1) ∧
      ∀ i j, clash e (g i) (g j) ↔ i ≠ j := by
  have pick (i : Fin (m + 2)) : ∃ g ∈ H, g.1 = i.val - 1 ∧
      (i.val = 0 → g = x) ∧ (i.val = 1 → g = y) := by
    by_cases h : i.val = 0
    · exact ⟨x, hx, by omega, fun _ => rfl, by omega⟩
    by_cases h' : i.val = 1
    · exact ⟨y, hy, by omega, by omega, fun _ => rfl⟩
    obtain ⟨g, hg, r⟩ := row (i.val - 1) (by omega)
    exact ⟨g, hg, r, by omega, by omega⟩
  choose g hg hr h₀ h₁ using pick
  refine ⟨g, hg, fun i => by rw [hr]; omega, ?_⟩
  intro i j
  constructor
  · rintro h rfl
    simp [clash] at h
  · intro hij
    by_cases eq : (g i).1 = (g j).1
    · rw [hr, hr] at eq
      have hxy : clash e x y := .inr ⟨zx, zy, ne, bad⟩
      rcases show (i.val = 0 ∧ j.val = 1) ∨ (j.val = 0 ∧ i.val = 1) by omega with h | h
      · rw [h₀ _ h.1, h₁ _ h.2]; exact hxy
      · rw [h₀ _ h.1, h₁ _ h.2]; exact (clash_symm ..).mp hxy
    · exact .inl eq

-- Realize the forbidden graph on representatives of the prescribed colors. The
-- common neighbor replaces the representative of its center.
private theorem embed_bad {Φ : GraphProperty} (her : IsHereditary Φ) {l h m q : ℕ}
    {b : Bool} {e : Bits} {f : Fin l → Point} {G : SimpleGraph (Fin l)}
    (good : Φ l G) (adj : ∀ i j, i ≠ j → (G.Adj i j ↔ denseRule b m e (f i) (f j)))
    {x : Fin l} (hn : ∀ i, (f i).1.1 < m + 1 → G.Adj x i)
    {Y : SimpleGraph (Fin h)} (bad : ¬Φ h Y) {v : Fin h} (hv : Y.IsUniversal v)
    (classes : Classes b (m + 2) Y v) (hq : 0 < q)
    (g : Fin (m + 2) → Group) (active : ∀ i, (g i).1 < m + 1)
    (cross : ∀ i j, clash e (g i) (g j) ↔ i ≠ j)
    (sub : ∀ i, pool f (g i) ⊆ range (q ^ 4))
    (big : ∀ i, 8 ^ h * (4 * q ^ 3) ≤ (pool f (g i)).card) : False := by
  classical
  obtain ⟨c, hc⟩ := classes
  let sign := fun i j => if changeSide b (Y.Adj i j) then (1 : ℤ) else -1
  have unit (i j) : sign i j = 1 ∨ sign i j = -1 := by unfold sign; split <;> simp
  have sym (i j) : sign i j = sign j i := by unfold sign; rw [adj_comm]
  obtain ⟨t, ht, pair⟩ := universal hq sign unit sym (fun i => pool f (g (c i)))
    (fun _ => sub _) (fun _ => big _)
  choose u hu using fun i => in_pool.mp (ht i)
  have inj : Function.Injective u := by
    intro i j eq
    by_contra ne
    apply (pair _ _ ne).1
    exact congrArg Prod.snd ((hu i).symm.trans (eq ▸ hu j))
  have act (i) : (f (u i)).1.1 < m + 1 := by rw [hu]; exact active _
  have na (i) : f (u i) ≠ apex m := by
    intro hi
    have := act i
    simp [hi, apex] at this
  apply forbid_extension her good bad hv u inj (fun i => hn _ (act i))
  intro i j ne hi hj
  rw [adj _ _ (inj.ne ne), denseRule, or_iff_right (na i), or_iff_right (na j),
    and_iff_right (act i), and_iff_right (act j), hu, hu]
  simp only [cross, (pair i j ne).2]
  by_cases eq : c i = c j
  · rw [hc i j ne hi hj eq]
    cases b <;> simp [changeSide, eq]
  · cases b <;> simp [sign, eq, changeSide]

private theorem scale_bound (m h n : ℕ) :
    (m + 2) * n * (8 ^ h * (4 * scale m h n ^ 3)) < scale m h n ^ 4 := by
  let q := scale m h n
  have hq : 0 < q := by unfold q scale; positivity
  have lt : (m + 2) * n * (8 ^ h * 4) < q := by
    unfold q scale
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
  convert Nat.mul_lt_mul_of_pos_right lt (show 0 < q ^ 3 by positivity) using 1
  · simp only [mul_assoc, q]
  · exact pow_succ' _ _

private theorem clique_of_dense {Φ : GraphProperty} (her : IsHereditary Φ)
    {h m n k : ℕ} {b : Bool} {e : Bits} {Y : SimpleGraph (Fin h)}
    (bad : ¬Φ h Y) {v : Fin h} (hv : Y.IsUniversal v) (classes : Classes b (m + 2) Y v)
    (hn : 0 < n) (hk : 0 < k)
    (sel : Selection Φ (m + 2) n (scale m h n ^ 4)
      (((m + 1) * n + k) * scale m h n ^ 4) (denseRule b m e)) : HasClique n k e := by
  obtain ⟨l, hl, f, hf, hm, G, conn, good, adj⟩ := sel
  let q := scale m h n
  have hq : 0 < q := by unfold q scale; positivity
  obtain ⟨H, sub, hc, big⟩ := heavy hf hm hl (scale_bound m h n)
  have row (a) (ha : a < m + 2) : ∃ g ∈ H, g.1 = a := by
    obtain ⟨g, hg⟩ := card_pos.mp (hk.trans_le (row_count sub hc a ha))
    exact ⟨g, mem_filter.mp hg⟩
  have pad : ∃ i, (f i).1.1 = m + 1 := by
    obtain ⟨g, hg, r⟩ := row (m + 1) (by omega)
    obtain ⟨t, ht⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (big _ hg))
    obtain ⟨i, hi⟩ := in_pool.mp ht
    exact ⟨i, by rw [hi]; exact r⟩
  have many : 1 < l := by
    have h₁ : 0 < (m + 1) * n := by positivity
    exact lt_of_lt_of_le (by omega : 1 < (m + 1) * n + k)
      ((Nat.le_mul_of_pos_right _ (Nat.pow_pos hq)).trans hl)
  obtain ⟨z, hz⟩ := common_neighbor conn adj pad many
  refine clique_of_groups _ (row_count sub hc 0 (by omega)) ?_ ?_
  · exact fun g hg => mem_range.mp (mem_product.mp (sub (mem_filter.mp hg).1)).2
  intro x hx y hy ne
  obtain ⟨hx, zx⟩ := mem_filter.mp hx
  obtain ⟨hy, zy⟩ := mem_filter.mp hy
  have diff : x.2 ≠ y.2 := fun h => ne (Prod.ext (zx.trans zy.symm) h)
  refine ⟨diff, ?_⟩
  by_contra he
  obtain ⟨g, hg, active, cross⟩ := color_groups row hx hy zx zy diff he
  exact embed_bad her good adj hz bad hv classes hq g active cross
    (fun _ => pool_sub hm _) (fun i => (big _ (hg i)).le)

private theorem dense_reduction {Φ : GraphProperty} (her : IsHereditary Φ)
    (nt : IsConnectedNontrivial Φ) {b : Bool} (small : ¬Bad Φ b 1) :
    Cslib.Complexity.PolyManyOneRed cliqueDec (inducedConnectedSubgraphWithPropertyPiDec Φ) := by
  obtain ⟨m, low, h, Y, bad, v, hv, classes⟩ := threshold her nt small
  apply reduction her nt (polyDense b m h)
  intro n k e hk hkn
  have hn := hk.trans_le hkn
  have hp : 0 < scale m h n ^ 4 := by unfold scale; positivity
  have size : (m + 1) * n + k ≤ (m + 2) * n := by rw [Nat.succ_mul (m + 1)]; omega
  rw [dense, accept_output Φ (Nat.mul_pos (by positivity) hp)
    (Nat.mul_le_mul_right _ size) (dense_symm b m e)]
  exact ⟨clique_of_dense her bad hv classes hn hk, select_dense low hn hp⟩

private theorem hardness {Φ : GraphProperty} (her : IsHereditary Φ) (nt : IsConnectedNontrivial Φ) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
      (inducedConnectedSubgraphWithPropertyPiDec Φ) := by
  apply satDec_polyManyOneRed_cliqueDec.trans
  by_cases h : ∀ b, Bad Φ b 1
  · obtain ⟨D, bound⟩ := degree_bound her h
    exact path_reduction her nt bound (all_paths her nt bound)
  · obtain ⟨b, hb⟩ := not_forall.mp h
    exact dense_reduction her nt hb

/-- **SAT reduces to INDUCED CONNECTED SUBGRAPH WITH PROPERTY Π for every hereditary property `Π`
that holds for arbitrarily large connected graphs but not for all connected graphs and can be
tested in polynomial time.** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT22]; Yannakakis (1978, 1979).
-/
public theorem satDec_polyManyOneRed_inducedConnectedSubgraphWithPropertyPi
    (Φ : GraphProperty) (hHer : IsHereditary Φ) (hNontriv : IsConnectedNontrivial Φ)
    (hPoly : propertyDec Φ ∈ MetaMathlibExt.ComplexityTheory.P) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (inducedConnectedSubgraphWithPropertyPiDec Φ) := by
  -- Only membership in NP needs the polynomial-time property test.
  have _ := hPoly
  exact hardness hHer hNontriv

end MetaMathlibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPi
