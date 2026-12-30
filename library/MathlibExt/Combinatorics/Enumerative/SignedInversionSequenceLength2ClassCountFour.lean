/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Batteries.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.SignedClassThirtyTwo
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2BarredPrefix
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC3
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC38
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC45
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2FirstBars
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2LastBars
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b0B00B0101
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b00b101
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b0B000b1
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b0B0101
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b00b100
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b00b101
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b0B0001
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b10b100
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0000
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0100
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B010b1
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0b000
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB0b1B0b0B010b0
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b0B010b0
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b1B0b0B00

/-!
# Signed Wilf classes of sets of four patterns

The sets of four length-2 signed patterns have exactly 195 different counting functions.

A set of patterns is coded by four octal digits, one for each pair of bars of the two letters: both
unbarred, only the second barred, only the first barred, both barred. A digit is the sum of the
codes `1`, `2` and `4` of the comparisons `<`, `=` and `>` of the first magnitude with the second
that the set contains. For example `0o1700` codes $\{01, 0\bar1, 0\bar0, 1\bar0\}$, and reversing
the digits exchanges barred and unbarred letters.

The certificate has two parts: `links` lists proved Wilf-equivalences between codes, and `reps`
lists one code for each class, in increasing lexicographic order of the numbers of avoiders of
lengths two to seven.
-/

namespace MetaMathlibExt.SignedWilfClassCountFour

open Finset

/-! ### Codes of sets of patterns -/

/-- The position of a pattern in the binary digits of a code. -/
private def idx (o : Ordering) (a b : Bool) : ℕ :=
  (if a then 0 else 6) + (if b then 0 else 3) + (match o with | .lt => 0 | .eq => 1 | .gt => 2)

private lemma idx_lt : ∀ (o : Ordering) (a b : Bool), idx o a b < 12 := by decide

/-- The set of patterns with code `m`. -/
private def patterns (m : ℕ) : Finset SignedPattern2 :=
  univ.filter fun q => m.testBit (idx q.ord q.bar₁ q.bar₂)

/-- The number of signed inversion sequences of length `n` that avoid the set with code `m`. -/
private noncomputable def avoiders (m n : ℕ) : ℕ := signedInvAvoidCount (patterns m) n

/-- In an avoider of the set with code `m`, the magnitude `y` with bar `b` may occur after the
magnitude `x` with bar `a`. -/
private def Ok (m x : ℕ) (a : Bool) (y : ℕ) (b : Bool) : Prop :=
  m.testBit (idx (compare x y) a b) = false

private lemma ok_iff (m x : ℕ) (a : Bool) (y : ℕ) (b : Bool) : Ok m x a y b ↔
    (x < y → m.testBit (idx .lt a b) = false) ∧ (x = y → m.testBit (idx .eq a b) = false) ∧
      (y < x → m.testBit (idx .gt a b) = false) := by
  unfold Ok
  rcases lt_trichotomy x y with h | rfl | h
  · simp [Nat.compare_eq_lt.2 h, h, h.ne, h.le]
  · simp
  · simp [Nat.compare_eq_gt.2 h, h, h.ne', h.le]

/-- Decide a statement about the letters allowed by a given code, by cases on the bars. -/
local macro "check_code" : tactic => `(tactic|
  ((repeat' first | refine Bool.forall_bool.2 ⟨?_, ?_⟩ | refine fun _ : ℕ => ?_) <;>
    simp [ok_iff, idx, Nat.testBit] <;> omega))

/-! ### Counting continuations -/

open Classical in
/-- The number of ways to continue a word with `n` letters, the first at position `p`, when the
letters that may still occur are those in `S`. -/
private noncomputable def cnt (m : ℕ) : ℕ → ℕ → (ℕ → Bool → Prop) → ℕ
  | 0, _, _ => 1
  | n + 1, p, S => ∑ x ∈ range (p + 1), ∑ a : Bool,
      if S x a then cnt m n (p + 1) (fun y b => S y b ∧ Ok m x a y b) else 0

/-- The continuations counted by `cnt`. -/
private abbrev Good (m p : ℕ) (S : ℕ → Bool → Prop) {n : ℕ} (w : Fin n → ℕ × Bool) : Prop :=
  (∀ i, (w i).1 ≤ p + i ∧ S (w i).1 (w i).2) ∧
    ∀ i j, i < j → Ok m (w i).1 (w i).2 (w j).1 (w j).2

private lemma good_cons {m p : ℕ} {S : ℕ → Bool → Prop} {n : ℕ} (x : ℕ × Bool)
    (w : Fin n → ℕ × Bool) : Good m p S (Fin.cons (α := fun _ => ℕ × Bool) x w) ↔
      (x.1 ≤ p ∧ S x.1 x.2) ∧ Good m (p + 1) (fun y b => S y b ∧ Ok m x.1 x.2 y b) w := by
  simp only [Good, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, add_zero,
    Fin.val_succ, Fin.not_lt_zero, Fin.succ_lt_succ_iff, false_implies, Fin.succ_pos, true_implies,
    true_and, forall_and, Nat.add_left_comm, Nat.add_comm]
  tauto

private lemma good_finite (m p : ℕ) (S : ℕ → Bool → Prop) (n : ℕ) :
    Finite {w : Fin n → ℕ × Bool // Good m p S w} :=
  Set.Finite.to_subtype (s := {w | Good m p S w}) <|
    (Set.Finite.pi' fun _ : Fin n => (Set.finite_Iic (p + n)).prod Set.finite_univ).subset
      fun w (hw : Good m p S w) i => ⟨(hw.1 i).1.trans (by omega), trivial⟩

private lemma cnt_eq_card (m n : ℕ) : ∀ p S,
    cnt m n p S = Nat.card {w : Fin n → ℕ × Bool // Good m p S w} := by
  classical
  induction n with
  | zero =>
    intro p S
    exact (Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩,
      ⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩⟩).symm
  | succ n ih =>
    intro p S
    let F (x : ℕ × Bool) := {w : Fin n → ℕ × Bool // S x.1 x.2 ∧
      Good m (p + 1) (fun y b => S y b ∧ Ok m x.1 x.2 y b) w}
    have key (x) : Nat.card (F x) =
        if S x.1 x.2 then cnt m n (p + 1) (fun y b => S y b ∧ Ok m x.1 x.2 y b) else 0 := by
      split_ifs with h
      · rw [ih]; exact Nat.card_congr (Equiv.subtypeEquivRight fun w => and_iff_right h)
      · have : IsEmpty (F x) := ⟨fun w => h w.2.1⟩
        exact Nat.card_of_isEmpty
    have hF (x) : Finite (F x) := by
      have := good_finite m (p + 1) (fun y b => S y b ∧ Ok m x.1 x.2 y b) n
      exact Finite.of_injective (fun w : F x => (⟨w.1, w.2.2⟩ :
        {w : Fin n → ℕ × Bool // Good m (p + 1) _ w})) fun a b h => Subtype.ext (congrArg (·.1) h)
    have hc (w : {w : Fin (n + 1) → ℕ × Bool // Good m p S w}) :=
      (good_cons _ _).1 ((Fin.cons_self_tail w.1).symm ▸ w.2)
    have hx (x : ℕ × Bool) : x ∈ range (p + 1) ×ˢ univ ↔ x.1 ≤ p := by simp
    let e : {w : Fin (n + 1) → ℕ × Bool // Good m p S w} ≃
        (x : (range (p + 1) ×ˢ univ : Finset (ℕ × Bool))) × F x :=
      { toFun w := ⟨⟨w.1 0, (hx _).2 (hc w).1.1⟩, Fin.tail w.1, (hc w).1.2, (hc w).2⟩
        invFun z := ⟨Fin.cons (α := fun _ => ℕ × Bool) z.1.1 z.2.1,
          (good_cons _ _).2 ⟨⟨(hx _).1 z.1.2, z.2.2.1⟩, z.2.2.2⟩⟩
        left_inv w := Subtype.ext (Fin.cons_self_tail w.1)
        right_inv _ := rfl }
    rw [Nat.card_congr e, Nat.card_sigma, sum_coe_sort (range (p + 1) ×ˢ univ)
      (fun x => Nat.card (F x)), sum_product, cnt]
    simp only [key]

private lemma avoiders_eq (m n : ℕ) : avoiders m n = cnt m n 0 fun _ _ => True := by
  rw [avoiders, cnt_eq_card, signedInvAvoidCount_eq_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun w => and_congr (by simp) ?_)
  simp only [signedInvSeqContains_iff, patterns, mem_filter, mem_univ, true_and, Ok]
  constructor
  · intro h i j hij
    by_contra hc
    exact h ⟨compare (w i).1 (w j).1, (w i).2, (w j).2⟩ (by simpa using hc)
      ⟨i, j, hij, rfl, rfl, rfl⟩
  · rintro h ⟨o, a, b⟩ hq ⟨i, j, hij, rfl, rfl, rfl⟩
    exact absurd hq (by simp [h i j hij])

/-- One step of the recursion: the next letter is unbarred with magnitude `x ∈ s` and leaves the
letters `T x`, or barred with magnitude `x ∈ s'` and leaves the letters `T' x`. -/
private lemma cnt_step {m n p : ℕ} {S : ℕ → Bool → Prop} (s s' : Finset ℕ)
    (T T' : ℕ → ℕ → Bool → Prop) (hs : ∀ x, x ∈ s ↔ x ≤ p ∧ S x false := by check_code)
    (hs' : ∀ x, x ∈ s' ↔ x ≤ p ∧ S x true := by check_code)
    (hT : ∀ x y b, x ≤ p → S x false → (S y b ∧ Ok m x false y b ↔ T x y b) := by check_code)
    (hT' : ∀ x y b, x ≤ p → S x true → (S y b ∧ Ok m x true y b ↔ T' x y b) := by check_code) :
    cnt m (n + 1) p S = ∑ x ∈ s, cnt m n (p + 1) (T x) + ∑ x ∈ s', cnt m n (p + 1) (T' x) := by
  classical
  have key (a) (s : Finset ℕ) (T : ℕ → ℕ → Bool → Prop) (hs : ∀ x, x ∈ s ↔ x ≤ p ∧ S x a)
      (hT : ∀ x y b, x ≤ p → S x a → (S y b ∧ Ok m x a y b ↔ T x y b)) :
      ∑ x ∈ range (p + 1), (if S x a then cnt m n (p + 1) (fun y b => S y b ∧ Ok m x a y b)
        else 0) = ∑ x ∈ s, cnt m n (p + 1) (T x) := by
    rw [← sum_filter, show (range (p + 1)).filter (S · a) = s by ext x; simp [hs]]
    refine sum_congr rfl fun x hx => congrArg _ (funext fun y => funext fun b => propext ?_)
    exact hT x y b ((hs x).1 hx).1 ((hs x).1 hx).2
  rw [cnt, sum_comm, Fintype.sum_bool, key _ _ _ hs hT, key _ _ _ hs' hT', add_comm]

/-- The count only depends on the rules between letters of `S`, up to an exchange of the bars at
the magnitudes selected by `φ`. -/
private lemma cnt_flip {m m' n : ℕ} (φ : ℕ → Bool) : ∀ {p : ℕ} {S S' : ℕ → Bool → Prop},
    (∀ x a, S x a ↔ S' x (a ^^ φ x)) →
    (∀ x a y b, S x a → S y b → (Ok m x a y b ↔ Ok m' x (a ^^ φ x) y (b ^^ φ y))) →
    cnt m n p S = cnt m' n p S' := by
  classical
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro p S S' hS h
    refine sum_congr rfl fun x _ => Fintype.sum_equiv
      ⟨(· ^^ φ x), (· ^^ φ x), fun _ => by simp, fun _ => by simp⟩ _ _ fun a => ?_
    simp only [Equiv.coe_fn_mk, ← hS]
    split_ifs with hx
    · exact ih (fun y b => (and_congr_right (h x a y b hx)).trans (and_congr_left' (hS y b)))
        fun y b z c hy hz => h y b z c hy.1 hz.1
    · rfl

private lemma cnt_congr {m n p : ℕ} {S S' : ℕ → Bool → Prop} (hS : ∀ x a, S x a ↔ S' x a) :
    cnt m n p S = cnt m n p S' :=
  congrArg _ (funext fun x => funext fun a => propext (hS x a))

/-- The count when all letters of `S` may follow one another; `s q` and `s' q` are the magnitudes
at most `q` of its unbarred and barred letters. -/
private lemma cnt_free {m n : ℕ} {S : ℕ → Bool → Prop} (s s' : ℕ → Finset ℕ) {p : ℕ}
    (h : ∀ x a y b, S x a → S y b → Ok m x a y b := by check_code)
    (hs : ∀ q x, p ≤ q → (x ∈ s q ↔ x ≤ q ∧ S x false) := by check_code)
    (hs' : ∀ q x, p ≤ q → (x ∈ s' q ↔ x ≤ q ∧ S x true) := by check_code) :
    cnt m n p S = ∏ i ∈ range n, ((s (p + i)).card + (s' (p + i)).card) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [cnt_step (s p) (s' p) (fun _ => S) (fun _ => S) (fun x => hs p x le_rfl)
      (fun x => hs' p x le_rfl) (fun x y b _ hx => and_iff_left_of_imp fun hy => h x _ y b hx hy)
      (fun x y b _ hx => and_iff_left_of_imp fun hy => h x _ y b hx hy),
      ih (fun q x hq => hs q x (by omega)) (fun q x hq => hs' q x (by omega)), prod_range_succ']
    simp [add_mul, mul_comm, add_right_comm, add_assoc]

/-- The count when all letters of `S` may follow one another and each magnitude occurs in `S`
either unbarred or barred, but not both. -/
private lemma cnt_rise {m n p : ℕ} (S : ℕ → Bool → Prop)
    (h : ∀ x a y b, S x a → S y b → Ok m x a y b := by check_code)
    (hS : ∀ y, S y true ↔ ¬ S y false := by check_code) :
    cnt m n p S = ∏ i ∈ range n, (p + i + 1) := by
  classical
  rw [cnt_free (fun q => (range (q + 1)).filter (S · false))
    (fun q => (range (q + 1)).filter (S · true)) h (by simp) (by simp)]
  refine prod_congr rfl fun i _ => ?_
  simp only [hS]
  rw [card_filter_add_card_filter_not, card_range]

/-- The number of weakly decreasing continuations whose letters all have bar `c` and magnitude at
most `x`. -/
private lemma cnt_desc {m n x p : ℕ} (c : Bool) (hx : x ≤ p)
    (h : ∀ x y, Ok m x c y c ↔ y ≤ x := by check_code) :
    cnt m n p (fun y b => b = c ∧ y ≤ x) = (x + n).choose n := by
  induction n generalizing x p with
  | zero => simp [cnt]
  | succ n ih =>
    have hs (z) : z ∈ range (x + 1) ↔ z ≤ p ∧ z ≤ x := by simp; omega
    have hT (z y b) (hz : z ≤ x) : (b = c ∧ y ≤ x) ∧ Ok m z c y b ↔ b = c ∧ y ≤ z := by
      constructor
      · rintro ⟨⟨rfl, _⟩, h'⟩; exact ⟨rfl, (h _ _).1 h'⟩
      · rintro ⟨rfl, h'⟩; exact ⟨⟨rfl, h'.trans hz⟩, (h _ _).2 h'⟩
    have key : ∑ z ∈ range (x + 1), cnt m n (p + 1) (fun y b => b = c ∧ y ≤ z) =
        (x + (n + 1)).choose (n + 1) := by
      rw [sum_congr rfl fun z hz => ih (by have := mem_range.1 hz; omega),
        Nat.sum_range_add_choose, ← add_assoc]
    cases c
    · rw [← key, cnt_step (range (x + 1)) ∅ (fun z y b => b = false ∧ y ≤ z) (fun _ _ _ => False)
        (by simpa using hs) (by simp) (fun z y b _ hz => hT z y b hz.2) (by simp)]
      simp
    · rw [← key, cnt_step ∅ (range (x + 1)) (fun _ _ _ => False) (fun z y b => b = true ∧ y ≤ z)
        (by simp) (by simpa using hs) (by simp) (fun z y b _ hz => hT z y b hz.2)]
      simp

/-- The avoiders are the continuations from any set `S` that contains the two possible first letters
and all letters that may follow them. -/
private lemma avoiders_eq_cnt {m n : ℕ} (S : ℕ → Bool → Prop) (h0 : ∀ b, S 0 b := by check_code)
    (h : ∀ a y b, Ok m 0 a y b → S y b := by check_code) : avoiders m n = cnt m n 0 S := by
  have hs (S : ℕ → Bool → Prop) (h0 : ∀ b, S 0 b) (a : Bool) (x : ℕ) :
      x ∈ ({0} : Finset ℕ) ↔ x ≤ 0 ∧ S x a := by
    simp only [mem_singleton, Nat.le_zero]
    exact ⟨fun h => ⟨h, h ▸ h0 _⟩, And.left⟩
  have hT (S : ℕ → Bool → Prop) (h : ∀ a y b, Ok m 0 a y b → S y b) (a : Bool) (x y : ℕ) (b : Bool)
      (hx : x ≤ 0) (_ : S x a) : S y b ∧ Ok m x a y b ↔ Ok m 0 a y b := by
    obtain rfl := Nat.le_zero.1 hx
    exact and_iff_right_of_imp (h _ _ _)
  cases n with
  | zero => exact signedInvAvoidCount_zero _
  | succ n =>
    rw [avoiders_eq, cnt_step {0} {0} (fun _ => Ok m 0 false) (fun _ => Ok m 0 true)
        (hs _ (by simp) _) (hs _ (by simp) _) (hT _ (by simp) _) (hT _ (by simp) _),
      cnt_step {0} {0} (fun _ => Ok m 0 false) (fun _ => Ok m 0 true) (hs _ h0 _) (hs _ h0 _)
        (hT _ h _) (hT _ h _)]

/-- The avoiders split by their first letter, `0` unbarred or barred; `T` and `T'` are the letters
that may follow it. -/
private lemma avoiders_succ {m n : ℕ} (T T' : ℕ → Bool → Prop)
    (hT : ∀ y b, Ok m 0 false y b ↔ T y b := by check_code)
    (hT' : ∀ y b, Ok m 0 true y b ↔ T' y b := by check_code) :
    avoiders m (n + 1) = cnt m n 1 T + cnt m n 1 T' := by
  rw [avoiders_eq, cnt_step {0} {0} (fun _ => T) (fun _ => T') (by simp) (by simp)
    (fun x y b hx _ => by obtain rfl := Nat.le_zero.1 hx; simp [hT])
    (fun x y b hx _ => by obtain rfl := Nat.le_zero.1 hx; simp [hT'])]
  simp

/-! ### Equivalences not proved in other modules

A lemma about one code is named after the code. -/

private lemma wilf_of_succ {m m' : ℕ} (h : ∀ n, avoiders m (n + 1) = avoiders m' (n + 1)) :
    avoiders m = avoiders m' := by
  funext n
  cases n with
  | zero => exact (signedInvAvoidCount_zero _).trans (signedInvAvoidCount_zero _).symm
  | succ n => exact h n

/-- Two codes are equivalent when their rules agree, up to an exchange of the bars at the magnitudes
selected by `φ`, on the first letter and the letters that may follow it. -/
private lemma wilf_flip {m m' : ℕ} (φ : ℕ → Bool)
    (h0 : ∀ a y b, Ok m 0 a y b ↔ Ok m' 0 (a ^^ φ 0) y (b ^^ φ y) := by check_code)
    (h : ∀ c x a y b, Ok m 0 c x a → Ok m 0 c y b →
      (Ok m x a y b ↔ Ok m' x (a ^^ φ x) y (b ^^ φ y)) := by check_code) :
    avoiders m = avoiders m' := by
  refine wilf_of_succ fun n => ?_
  have key (c) := cnt_flip (n := n) (p := 1) φ (h0 c) (h c)
  rw [avoiders_succ _ _ (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl,
    avoiders_succ _ _ (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl, key, key]
  cases φ 0 <;> simp [add_comm]

/-! #### Codes equivalent to `0o5210` -/

private lemma cnt_7010 (n : ℕ) : ∀ p, cnt 0o7010 n p (fun y b => b = true ∨ y = 0) =
    cnt 0o5210 n p (fun y b => b = true ∨ y = 0) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro p
    rw [cnt_step {0} (range (p + 1)) (fun _ _ b => b = true) (fun _ y b => b = true ∨ y = 0),
      cnt_step {0} (range (p + 1)) (fun _ y b => b = true ↔ 0 < y) (fun _ y b => b = true ∨ y = 0),
      cnt_rise (fun _ b => b = true), cnt_rise (fun y b => b = true ↔ 0 < y)]
    simp only [ih]

private lemma cnt_5030 (n : ℕ) : ∀ p, cnt 0o5030 n p (fun y b => b = true ∨ y = 0) =
    cnt 0o5210 n p (fun y b => b = true ∨ y = 0) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro p
    rw [cnt_step {0} (range (p + 1)) (fun _ y b => b = true ∨ y = 0)
        (fun x y b => b = true ∨ 0 < x ∧ y = 0),
      cnt_step {0} (range (p + 1)) (fun _ y b => b = true ↔ 0 < y) (fun _ y b => b = true ∨ y = 0),
      sum_range_succ', sum_range_succ' _ p, cnt_rise (fun y b => b = true ↔ 0 < y),
      ← cnt_rise (m := 0o5030) (fun _ b => b = true)]
    simp [ih, add_comm, add_left_comm]

private lemma wilf_7010 : avoiders 0o7010 = avoiders 0o5210 := wilf_of_succ fun n => by
  rw [avoiders_succ (fun _ b => b = true) (fun y b => b = true ∨ y = 0),
    avoiders_succ (fun y b => b = true ↔ 0 < y) (fun y b => b = true ∨ y = 0), cnt_7010,
    cnt_rise (fun _ b => b = true), cnt_rise (fun y b => b = true ↔ 0 < y)]

private lemma wilf_5030 : avoiders 0o5030 = avoiders 0o5210 := wilf_of_succ fun n => by
  rw [avoiders_succ (fun y b => b = true ∨ y = 0) (fun _ b => b = true),
    avoiders_succ (fun y b => b = true ↔ 0 < y) (fun y b => b = true ∨ y = 0), cnt_5030,
    cnt_rise (fun _ b => b = true), cnt_rise (fun y b => b = true ↔ 0 < y), add_comm]

/-! #### Codes counted by the arrangement numbers -/

/-- The number of sequences of distinct elements of a set with `n` elements. -/
private def arrangements : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * arrangements n + 1

private lemma arrangements_rec {f : ℕ → ℕ → ℕ} (h0 : ∀ p, f 0 p = 1)
    (h : ∀ n p, f (n + 1) p = f n (p + 1) + ∏ i ∈ range (n + 1), (p + i + 1)) (n : ℕ) :
    ∀ p, f (n + 1) p = (p + n + 1) * f n p + 1 := by
  induction n with
  | zero => intro p; simp [h, h0, add_comm]
  | succ n ih => intro p; rw [h, ih, h n p, prod_range_succ _ (n + 1)]; ring

private lemma avoiders_eq_arrangements {m : ℕ} (S : ℕ → ℕ → Bool → Prop)
    (h : ∀ n p, cnt m (n + 1) p (S p) =
      cnt m n (p + 1) (S (p + 1)) + ∏ i ∈ range (n + 1), (p + i + 1))
    (h0 : ∀ b, S 0 0 b := by check_code) (h1 : ∀ a y b, Ok m 0 a y b → S 0 y b := by check_code) :
    avoiders m = arrangements := by
  funext n
  rw [avoiders_eq_cnt (S 0) h0 h1]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [arrangements_rec (f := fun n p => cnt m n p (S p)) (fun _ => rfl) h, ih, arrangements,
      zero_add]

private lemma avoiders_6030 : avoiders 0o6030 = arrangements := by
  refine avoiders_eq_arrangements (fun p y b => b = true ∨ p ≤ y) fun n p => ?_
  rw [cnt_step {p} (range (p + 1)) (fun _ y b => b = true ∨ p + 1 ≤ y) (fun _ _ b => b = true),
    cnt_rise (fun _ b => b = true), prod_range_succ']
  simp [mul_comm, add_right_comm, add_assoc]

private lemma avoiders_0701 : avoiders 0o0701 = arrangements := by
  refine avoiders_eq_arrangements (fun _ y b => b = true → y = 0) fun n p => ?_
  rw [cnt_step (range (p + 1)) {0} (fun _ _ b => b = false) (fun _ y b => b = true → y = 0),
    cnt_rise (fun _ b => b = false), prod_range_succ']
  simp [mul_comm, add_comm, add_left_comm]

private lemma avoiders_0503 : avoiders 0o0503 = arrangements := by
  refine avoiders_eq_arrangements (fun _ y b => b = true → y = 0) fun n p => ?_
  rw [cnt_step (range (p + 1)) {0} (fun x y b => b = true → x = 0 ∧ y = 0) (fun _ _ b => b = false),
    cnt_rise (fun _ b => b = false), prod_range_succ', sum_range_succ']
  have := cnt_rise (m := 0o0503) (n := n) (p := p + 1) (fun _ b => b = false)
  simp [this, mul_comm, add_comm, add_left_comm]
  ring

private lemma avoiders_0702 : avoiders 0o0702 = arrangements := by
  refine avoiders_eq_arrangements (fun p y b => b = true → p ≤ y) fun n p => ?_
  rw [cnt_step (range (p + 1)) {p} (fun _ _ b => b = false) (fun _ y b => b = true → p + 1 ≤ y),
    cnt_rise (fun _ b => b = false), prod_range_succ']
  simp [mul_comm, add_comm, add_left_comm]

private lemma avoiders_1700 : avoiders 0o1700 = arrangements := funext fun n => by
  have key (n : ℕ) : ∀ p, cnt 0o1700 n p (fun _ _ => True) =
      (p + n).choose n * arrangements n := by
    induction n with
    | zero => intro p; simp [cnt, arrangements]
    | succ n ih =>
      intro p
      rw [cnt_step (range (p + 1)) (range (p + 1)) (fun x y b => b = false ∧ y ≤ x)
        (fun _ _ _ => True),
        sum_congr rfl fun x hx => cnt_desc false (by have := mem_range.1 hx; omega),
        Nat.sum_range_add_choose, ih, sum_const, card_range, arrangements, smul_eq_mul]
      have := Nat.choose_succ_right_eq (p + 1 + n) n
      rw [Nat.add_sub_cancel] at this
      rw [← mul_assoc, mul_comm (p + 1), ← this, show p + (n + 1) = p + 1 + n by omega,
        show p + n + 1 = p + 1 + n by omega]
      ring
  rw [avoiders_eq, key]; simp

/-! #### Codes counted by a sum of factorials -/

/-- The number of avoiders of length `n + 1` for the codes of this class. -/
private def factorialSum (n : ℕ) : ℕ :=
  (n + 1).factorial + ∑ k ∈ range (n + 1), (k + 1).factorial

private lemma prod_add_two (n : ℕ) : ∏ i ∈ range n, (1 + i + 1) = (n + 1).factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod_range_succ, ih, Nat.factorial_succ (n + 1), mul_comm, add_comm 1]

private lemma two_mul_prod_add_three (n : ℕ) :
    2 * ∏ i ∈ range n, (i + 3) = (n + 2).factorial := by
  rw [← prod_add_two (n + 1), prod_range_succ', mul_comm]
  exact congrArg (· * 2) (prod_congr rfl fun i _ => by omega)

private lemma prod_succ (n d : ℕ) :
    ∏ i ∈ range (n + 1), (d + i + 1) = (d + 1) * ∏ i ∈ range n, (d + 1 + i + 1) := by
  rw [prod_range_succ', mul_comm]
  exact congrArg _ (prod_congr rfl fun i _ => by omega)

private lemma avoiders_2430 (n : ℕ) : avoiders 0o2430 (n + 1) = factorialSum n := by
  have hY (n r p : ℕ) : cnt 0o2430 n p (fun y b => b = true ∧ r ≤ y) =
      ∏ i ∈ range n, (p + i + 1 - r) := by
    rw [cnt_free (fun _ => ∅) (fun q => Icc r q)]; simp
  have hX (n : ℕ) : ∀ r, cnt 0o2430 n (r + 1) (fun y b => if b then r ≤ y else r < y) =
      ∑ k ∈ range (n + 1), (k + 1).factorial := by
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro r
      rw [cnt_step {r + 1} (Icc r (r + 1)) (fun _ y b => if b then r + 1 ≤ y else r + 1 < y)
        (fun _ y b => b = true ∧ r ≤ y), sum_range_succ _ (n + 1), ← two_mul_prod_add_three, hY,
        sum_singleton, ih, sum_const, Nat.card_Icc, show r + 1 + 1 - r = 2 by omega, smul_eq_mul]
      exact congrArg (_ + 2 * ·) (prod_congr rfl fun i _ => by omega)
  rw [avoiders_succ (fun y b => if b then 0 ≤ y else 0 < y) (fun y b => b = true ∧ 0 ≤ y), hX n 0,
    hY, factorialSum, ← prod_add_two, add_comm]
  rfl

private lemma avoiders_2610 {m : ℕ} (hm : m = 0o2610 ∨ m = 0o6210) (n : ℕ) :
    avoiders m (n + 1) = factorialSum n := by
  have hG (n : ℕ) : ∀ r d, cnt m n (r + d) (fun y b => if b then r ≤ y else y = r) =
      ∏ i ∈ range n, (d + i + 1) + n * ∏ i ∈ range (n - 1), (d + i + 1) := by
    induction n with
    | zero => intros; simp [cnt]
    | succ n ih =>
      intro r d
      have h : cnt m (n + 1) (r + d) (fun y b => if b then r ≤ y else y = r) =
          ∏ i ∈ range n, (d + i + 1) +
            (d + 1) * cnt m n (r + (d + 1)) (fun y b => if b then r ≤ y else y = r) := by
        rw [prod_congr rfl fun i _ => (by simp; omega :
          d + i + 1 = (∅ : Finset ℕ).card + (Ioc r (r + d + 1 + i)).card)]
        rcases hm with rfl | rfl
        all_goals
          rw [cnt_step {r} (Icc r (r + d)) (fun _ y b => b = true ∧ r < y)
            (fun _ y b => if b then r ≤ y else y = r), sum_singleton,
            cnt_free (fun _ => ∅) (fun q => Ioc r q)]
          simp [add_assoc]
      rw [h, ih, prod_succ, Nat.add_sub_cancel]
      cases n with
      | zero => simp; ring
      | succ n => rw [Nat.add_sub_cancel, prod_succ n]; ring
  have hE (n : ℕ) : ∀ p, cnt m (n + 1) p (fun y _ => p ≤ y) = factorialSum n := by
    have h (n p : ℕ) : cnt m (n + 1) p (fun y _ => p ≤ y) = cnt m n (p + 1) (fun y _ => p + 1 ≤ y) +
        cnt m n (p + 1) (fun y b => if b then p ≤ y else y = p) := by
      rcases hm with rfl | rfl
      all_goals
        rw [cnt_step {p} {p} (fun _ y _ => p + 1 ≤ y) (fun _ y b => if b then p ≤ y else y = p),
          sum_singleton, sum_singleton]
    induction n with
    | zero => intro p; rw [h]; rfl
    | succ n ih =>
      intro p
      rw [h, ih, hG, prod_add_two, Nat.add_sub_cancel, prod_add_two, factorialSum, factorialSum,
        sum_range_succ _ (n + 1), Nat.factorial_succ (n + 1)]
      ring
  rw [avoiders_eq, ← hE n 0]
  exact cnt_congr (by simp)

private lemma avoiders_0710 (n : ℕ) : avoiders 0o0710 (n + 1) = factorialSum n := by
  have hK (n : ℕ) : ∀ p, cnt 0o0710 n p (fun y b => b = true ∨ y = 0) =
      ∑ j ∈ range (n + 1), ∏ i ∈ range j, (p + i + 1) := by
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro p
      rw [cnt_step {0} (range (p + 1)) (fun _ y b => b = false ∧ y = 0)
        (fun _ y b => b = true ∨ y = 0), sum_singleton, cnt_free (fun _ => {0}) (fun _ => ∅),
        sum_range_succ' _ (n + 1)]
      simp [ih, prod_succ, mul_sum, add_comm]
  rw [avoiders_succ (fun _ b => b = false) (fun y b => b = true ∨ y = 0), hK,
    cnt_rise (fun _ b => b = false), factorialSum]
  simp [prod_add_two]

/-! #### Codes counted by `3 * 2 ^ n - 2 * n - 2` -/

private lemma cnt_barred_or_zero {m : ℕ} (hm : m = 0o5041 ∨ m = 0o1441) (n : ℕ) : ∀ p,
    cnt m n p (fun y b => b = true ∨ y = 0) + n + 1 =
      2 ^ n + ∑ k ∈ range (n + 1), (p + n).choose k := by
  induction n with
  | zero => intro p; simp [cnt]
  | succ n ih =>
    intro p
    have h : cnt m (n + 1) p (fun y b => b = true ∨ y = 0) + 1 =
        cnt m n (p + 1) (fun y b => b = true ∨ y = 0) + 2 ^ n + (p + (n + 1)).choose (n + 1) := by
      have hs := Nat.sum_range_add_choose p n
      rw [sum_range_succ', Nat.zero_add, Nat.choose_self] at hs
      rw [← add_assoc p, ← hs]
      rcases hm with rfl | rfl
      all_goals
        rw [cnt_step {0} (range (p + 1)) (fun _ y b => b = true ∨ y = 0)
          (fun x y b => (b = true ∨ x = 0) ∧ y ≤ x), sum_singleton, sum_range_succ',
          cnt_free (S := fun y b => (b = true ∨ 0 = 0) ∧ y ≤ 0) (fun _ => {0}) (fun _ => {0}),
          sum_congr rfl fun x hx => (cnt_congr (by simp)).trans
            (cnt_desc (x := x + 1) true (by have := mem_range.1 hx; omega))]
        simp
        ring
    have := ih (p + 1)
    rw [show p + 1 + n = p + (n + 1) by omega] at this
    rw [sum_range_succ, pow_succ]
    omega

private lemma cnt_unbarred_or_zero {m : ℕ} (hm : m = 0o5041 ∨ m = 0o5005) (n : ℕ) : ∀ p,
    cnt m n p (fun y b => b = false ∨ y = 0) + p + n + 1 = (p + 2) * 2 ^ n := by
  induction n with
  | zero => intro p; simp [cnt]; ring
  | succ n ih =>
    intro p
    have h : cnt m (n + 1) p (fun y b => b = false ∨ y = 0) =
        (p + 1) * 2 ^ n + cnt m n (p + 1) (fun y b => b = false ∨ y = 0) := by
      rcases hm with rfl | rfl
      all_goals
        rw [cnt_step (range (p + 1)) {0} (fun x y b => if b then y = 0 else y = x)
          (fun _ y b => b = false ∨ y = 0), sum_singleton,
          sum_congr rfl fun x hx => cnt_free (fun _ => {x}) (fun _ => {0}) (hs := ?_)]
        · simp
        · rintro q y hq; have := mem_range.1 hx; simp; omega
    have := ih (p + 1)
    rw [h, pow_succ]
    linarith

private lemma avoiders_5041 (n : ℕ) : avoiders 0o5041 (n + 1) + 2 * n + 4 = 6 * 2 ^ n := by
  rw [avoiders_succ (fun y b => b = true ∨ y = 0) (fun y b => b = false ∨ y = 0)]
  have h1 := cnt_barred_or_zero (.inl rfl) n 1
  have h2 := cnt_unbarred_or_zero (.inl rfl) n 1
  have h3 := Nat.sum_range_choose (n + 1)
  rw [sum_range_succ, Nat.choose_self, pow_succ] at h3
  rw [add_comm 1 n] at h1
  omega

private lemma avoiders_1441 (n : ℕ) : avoiders 0o1441 (n + 1) + 2 * n + 4 = 6 * 2 ^ n := by
  rw [avoiders_succ (fun y b => b = true ∨ y = 0) (fun y b => b = false ∨ y = 0),
    ← cnt_flip (m := 0o1441) (S := fun y b => b = true ∨ y = 0)
      (S' := fun y b => b = false ∨ y = 0) (fun _ => true) (by check_code) (by check_code)]
  have h1 := cnt_barred_or_zero (.inr rfl) n 1
  have h3 := Nat.sum_range_choose (n + 1)
  rw [sum_range_succ, Nat.choose_self, pow_succ] at h3
  rw [add_comm 1 n] at h1
  omega

private lemma avoiders_5005 (n : ℕ) : avoiders 0o5005 (n + 1) + 2 * n + 4 = 6 * 2 ^ n := by
  rw [avoiders_succ (fun y b => b = true ∨ y = 0) (fun y b => b = false ∨ y = 0),
    ← cnt_flip (m := 0o5005) (S := fun y b => b = false ∨ y = 0)
      (S' := fun y b => b = true ∨ y = 0) (fun _ => true) (by check_code) (by check_code)]
  have h2 := cnt_unbarred_or_zero (.inr rfl) n 1
  omega

/-! #### Codes in which barred letters impose nothing on later letters -/

private lemma wilf_of_unbarred {m m' : ℕ} (hm : ∀ x y b, Ok m x true y b := by check_code)
    (hm' : ∀ x y b, Ok m' x true y b := by check_code)
    (h : ∀ n x p, x < p → cnt m n p (Ok m x false) = cnt m' n p (Ok m' x false)) :
    avoiders m = avoiders m' := by
  funext n
  rw [avoiders_eq, avoiders_eq]
  generalize 0 = p
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [cnt_step (range (p + 1)) (range (p + 1)) (Ok m · false) (fun _ _ _ => True)
        (by simp) (by simp) (by simp) (by simp [hm]),
      cnt_step (range (p + 1)) (range (p + 1)) (Ok m' · false) (fun _ _ _ => True)
        (by simp) (by simp) (by simp) (by simp [hm']), ih,
      sum_congr rfl fun x hx => h n x (p + 1) (mem_range.1 hx)]

private lemma wilf_7100 : avoiders 0o7100 = avoiders 0o5300 :=
  wilf_of_unbarred (h := fun n x p hx => by
    rw [cnt_free (fun _ => ∅) (fun _ => range (x + 1)) (hs' := ?_),
      cnt_free (fun _ => {x}) (fun _ => range x) (hs := ?_) (hs' := ?_)]
    · simp [add_comm]
    all_goals intro q y hq; simp [ok_iff, idx, Nat.testBit]; omega)

private lemma wilf_7400 : avoiders 0o7400 = avoiders 0o5600 :=
  wilf_of_unbarred (h := fun n x p hx => by
    rw [cnt_free (fun _ => ∅) (fun q => Icc x q),
      cnt_free (fun _ => {x}) (fun q => Ioc x q) (hs := ?_)]
    · refine prod_congr rfl fun i _ => ?_
      simp; omega
    · intro q y hq; simp [ok_iff, idx, Nat.testBit]; omega)

/-! #### Codes counted by the factorials -/

private lemma avoiders_6600 (n : ℕ) : avoiders 0o6600 n = (n + 1).factorial := by
  have key (n : ℕ) : ∀ r e, cnt 0o6600 n (r + e) (fun y _ => r ≤ y) =
      (n + 1) * ∏ i ∈ range n, (e + i + 1) := by
    induction n with
    | zero => intros; simp [cnt]
    | succ n ih =>
      intro r e
      have hsum (e : ℕ) : ∑ j ∈ range (e + 1), (n + 1) * ∏ i ∈ range n, (j + i + 1) =
          ∏ i ∈ range (n + 1), (e + i + 1) := by
        induction e with
        | zero => simp [prod_range_succ, mul_comm]
        | succ e ih => rw [sum_range_succ, ih, prod_succ, prod_range_succ]; ring
      rw [cnt_step (Ico r (r + e + 1)) (Ico r (r + e + 1)) (fun x y _ => x + 1 ≤ y)
        (fun _ y _ => r ≤ y), sum_Ico_eq_sum_range, ← sum_range_reflect,
        show r + e + 1 - r = e + 1 by omega,
        sum_congr rfl fun j hj => (congrArg (cnt _ _ · _) (by have := mem_range.1 hj; omega)).trans
          (ih (r + (e + 1 - 1 - j) + 1) j), hsum, sum_const, add_assoc r, ih, prod_succ]
      simp
      ring
  rw [avoiders_eq_cnt (fun y _ => 0 ≤ y), key n 0 0, Nat.factorial_succ,
    ← prod_range_add_one_eq_factorial]
  simp

private lemma avoiders_5410 (n : ℕ) : avoiders 0o5410 n = (n + 1).factorial := by
  cases n with
  | zero => exact signedInvAvoidCount_zero _
  | succ n =>
    rw [avoiders_succ (fun y b => b = true ∨ y = 0) (fun y b => b = true ∨ y = 0), ← two_mul,
      cnt_free (fun _ => {0}) (fun q => range (q + 1)), ← two_mul_prod_add_three]
    exact congrArg _ (prod_congr rfl fun i _ => by simp; omega)

/-! #### Codes counted by the central binomial coefficients -/

/-- The number of weakly increasing continuations with `n` unbarred letters when `e + 1` values
are available for the first one. -/
private def ballot : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, e => ∑ j ∈ range (e + 1), ballot n (j + 1)

private lemma sum_ballot (n : ℕ) : ∀ k, ∑ j ∈ range k, ballot n (j + 1) +
    (2 * n + 1 + k).choose n = (2 * n + 1 + k).choose (n + 1) := by
  induction n with
  | zero => intro k; simp [ballot, add_comm]
  | succ n ih =>
    intro k
    induction k with
    | zero => simpa using (Nat.choose_symm_half (n + 1)).symm
    | succ k ih' =>
      have h := ih (k + 1 + 1)
      rw [show 2 * n + 1 + (k + 1 + 1) = 2 * (n + 1) + 1 + k by ring] at h
      rw [sum_range_succ, ballot, ← add_assoc, Nat.choose_succ_succ',
        Nat.choose_succ_succ' _ (n + 1)]
      omega

private lemma avoiders_4501 : avoiders 0o4501 = Nat.centralBinom := funext fun n => by
  have hI (n : ℕ) : ∀ r e, cnt 0o4501 n (r + e) (fun y b => b = false ∧ r ≤ y) = ballot n e := by
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro r e
      rw [cnt_step (Ico r (r + e + 1)) ∅ (fun x y b => b = false ∧ x ≤ y) (fun _ _ _ => False),
        sum_Ico_eq_sum_range, ← sum_range_reflect, show r + e + 1 - r = e + 1 by omega,
        sum_empty, add_zero, ballot]
      refine sum_congr rfl fun j hj => (congrArg (cnt _ _ · _) ?_).trans (ih _ _)
      have := mem_range.1 hj; omega
  have hJ (n : ℕ) : ∀ p, cnt 0o4501 n p (fun y b => b = false ∨ y = 0) = (2 * n + p).choose n := by
    induction n with
    | zero => intro p; simp [cnt]
    | succ n ih =>
      intro p
      have h := sum_ballot n p
      rw [cnt_step (range (p + 1)) {0} (fun x y b => (b = false ∨ x = 0 ∧ y = 0) ∧ x ≤ y)
        (fun _ y b => b = false ∨ y = 0), sum_singleton, sum_range_succ', ← sum_range_reflect,
        sum_congr rfl fun j hj => (cnt_congr (S' := fun y b => b = false ∧ p - 1 - j + 1 ≤ y)
          (by simp)).trans
          ((congrArg (cnt _ _ · _) (by have := mem_range.1 hj; omega)).trans (hI _ _ (j + 1))),
        cnt_congr (S' := fun y b => b = false ∨ y = 0) (by simp),
        ih, show 2 * n + (p + 1) = 2 * n + 1 + p by ring,
        show 2 * (n + 1) + p = 2 * n + 1 + p + 1 by ring, Nat.choose_succ_succ']
      omega
  rw [avoiders_eq_cnt (fun y b => b = false ∨ y = 0), hJ, add_zero, Nat.centralBinom]

private lemma sum_choose_succ (N k : ℕ) : ∑ i ∈ range (k + 1), (N + 1).choose i =
    ∑ i ∈ range (k + 1), N.choose i + ∑ i ∈ range k, N.choose i := by
  rw [sum_range_succ', sum_range_succ' (N.choose ·)]
  simp only [Nat.choose_succ_succ', sum_add_distrib, Nat.choose_zero_right]
  ring

private lemma avoiders_4411 : avoiders 0o4411 = Nat.centralBinom := funext fun n => by
  have hD (n : ℕ) : ∀ r j p, r + j ≤ p → cnt 0o4411 n p (fun y _ => r ≤ y ∧ y ≤ r + j) =
      2 ^ n * (j + n).choose n := by
    induction n with
    | zero => intros; simp [cnt]
    | succ n ih =>
      intro r j p hp
      rw [cnt_step (Ico r (r + j + 1)) (Ico r (r + j + 1)) (fun x y _ => x ≤ y ∧ y ≤ r + j)
        (fun x y _ => r ≤ y ∧ y ≤ x) (hs := ?_) (hs' := ?_)]
      · rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, show r + j + 1 - r = j + 1 by omega,
          sum_congr rfl fun i _ => ih r i (p + 1) (by have := mem_range.1 ‹_›; omega),
          ← sum_range_reflect, sum_congr rfl fun i hi => (cnt_congr
            (S' := fun y _ => r + (j - i) ≤ y ∧ y ≤ r + (j - i) + i)
            (by have := mem_range.1 hi; intro y _; omega)).trans
            (ih (r + (j - i)) i (p + 1) (by have := mem_range.1 hi; omega)),
          ← mul_sum, Nat.sum_range_add_choose, pow_succ, ← add_assoc]
        ring
      all_goals intro x; simp; omega
  have hK (n : ℕ) : ∀ e r, cnt 0o4411 n (r + e) (fun y _ => r ≤ y) +
      2 ^ n * ∑ i ∈ range e, (n + e).choose i =
        ∑ i ∈ range (e + 1), (2 * n + e).choose (n + i) := by
    induction n with
    | zero => intro e r; simp [cnt, sum_range_succ, add_comm]
    | succ n ih =>
      have h (r e : ℕ) : cnt 0o4411 (n + 1) (r + e) (fun y _ => r ≤ y) =
          ∑ j ∈ range (e + 1), cnt 0o4411 n (0 + (j + 1)) (fun y _ => 0 ≤ y) +
            2 ^ n * (e + n + 1).choose (n + 1) := by
        rw [cnt_step (Ico r (r + e + 1)) (Ico r (r + e + 1)) (fun x y _ => x ≤ y)
          (fun x y _ => r ≤ y ∧ y ≤ x), sum_Ico_eq_sum_range, sum_Ico_eq_sum_range,
          show r + e + 1 - r = e + 1 by omega,
          sum_congr rfl fun i _ => hD n r i (r + e + 1) (by have := mem_range.1 ‹_›; omega),
          ← mul_sum, Nat.sum_range_add_choose, ← sum_range_reflect]
        refine congrArg (· + _) (sum_congr rfl fun j hj => ?_)
        rw [show r + e + 1 = r + (e + 1 - 1 - j) + (j + 1) by have := mem_range.1 hj; omega]
        exact Nat.add_right_cancel ((ih _ _).trans (ih _ _).symm)
      intro e
      induction e with
      | zero =>
        intro r
        have h1 := ih 1 0
        have h2 := Nat.choose_succ_succ' (2 * n + 1) n
        rw [h]
        simp only [sum_range_succ, range_zero, sum_empty, zero_add, add_zero, mul_zero, mul_one,
          Nat.choose_self, Nat.choose_zero_right] at h1 ⊢
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
        omega
      | succ e ih' =>
        intro r
        have h1 := h r (e + 1)
        have h2 := h r e
        have h3 := ih (e + 1 + 1) 0
        have h4 := ih' r
        have h5 := sum_choose_succ (n + e + 1) e
        have h6 : ∑ i ∈ range (e + 1 + 1), (2 * n + e + 2 + 1).choose (n + 1 + i) =
            ∑ i ∈ range (e + 1 + 1), (2 * n + e + 2).choose (n + i) +
              ∑ i ∈ range (e + 1 + 1), (2 * n + e + 2).choose (n + 1 + i) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [add_right_comm n 1 i, Nat.choose_succ_succ']
        rw [sum_range_succ, show e + 1 + n + 1 = n + e + 1 + 1 by ring,
          Nat.choose_succ_succ'] at h1
        rw [show e + n + 1 = n + e + 1 by ring] at h2
        rw [sum_range_succ _ (e + 1), sum_range_succ _ (e + 1 + 1),
          show n + (e + 1 + 1) = n + e + 1 + 1 by ring, Nat.choose_succ_succ' _ e,
          show 2 * n + (e + 1 + 1) = 2 * n + e + 2 by ring,
          ← Nat.choose_symm_of_eq_add (show n + e + 1 = n + (e + 1) by ring)] at h3
        rw [show n + 1 + e = n + e + 1 by ring, show 2 * (n + 1) + e = 2 * n + e + 2 by ring] at h4
        rw [sum_range_succ (fun i => (n + e + 1).choose i)] at h5
        rw [sum_range_succ (fun i => (2 * n + e + 2).choose (n + 1 + i))] at h6
        rw [show n + 1 + (e + 1) = n + e + 1 + 1 by ring] at h6 ⊢
        rw [h5] at h3
        rw [show 2 * (n + 1) + (e + 1) = 2 * n + e + 2 + 1 by ring, h1, h6, ← h4, h2, h5, pow_succ]
        linarith
  rw [avoiders_eq_cnt (fun y _ => 0 ≤ y)]
  simpa [Nat.centralBinom] using hK n 0 0

/-! ### The certificate -/

/-- An equivalence of explicit sets, in terms of their codes. -/
private lemma of_eq {m m' : ℕ} {B C : Finset SignedPattern2}
    (h : signedInvAvoidCount B = signedInvAvoidCount C) (hB : patterns m = B := by decide)
    (hC : patterns m' = C := by decide) : avoiders m = avoiders m' := by
  unfold avoiders
  rw [hB, hC, h]

/-- A proved Wilf-equivalence between two codes. -/
private structure Link where
  (src tgt : ℕ)
  wilf : avoiders src = avoiders tgt

/-- Wilf-equivalences from a code to the code listed in `reps` for its class. -/
private def links : List Link := [
  ⟨0o1061, 0o1025, of_eq signedInvSeq_wilf_and_gf_b1b0_b0b1_b00_01.1.symm⟩,
  ⟨0o0312, 0o0311, of_eq signedInvSeq_wilf_b0b1_b01_0b1_0b0.symm⟩,
  ⟨0o0113, 0o0131, of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_0b1.1⟩,
  ⟨0o0322, 0o0131, of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_0b1.2.1.symm⟩,
  ⟨0o1141, 0o1105, of_eq signedInvSeq_wilf_and_gf_b1b0_b0b1_0b1_01.1.symm⟩,
  ⟨0o2034, 0o1016, of_eq signedInvSeq_wilf_b1b0_b0b0_b01_01.symm⟩,
  ⟨0o0264, 0o0246, of_eq signedInvSeq_wilf_b1b0_b10_b0b0_0b0.symm⟩,
  ⟨0o0605, 0o0407, of_eq signedInvSeq_wilf_b1b0_b0b1_b0b0_1b0.1.symm⟩,
  ⟨0o0624, 0o0426, of_eq signedInvSeq_wilf_b1b0_b0b1_b0b0_1b0.2.symm⟩,
  ⟨0o2160, 0o2340, of_eq signedInvSeq_wilf_b10_b00_0b1_00⟩,
  ⟨0o1212, 0o1032, of_eq signedInvSeq_wilf_and_gf_b0b0_b00_b01_01.1.symm⟩,
  ⟨0o1103, 0o2111, of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_0b1_01.1⟩,
  ⟨0o2211, 0o2111, of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_0b1_01.2.1.symm⟩,
  ⟨0o0123, 0o0303, of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b00_0b1.1⟩,
  ⟨0o0321, 0o0303, of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b00_0b1.2.1.symm⟩,
  ⟨0o0330, 0o0303, of_eq <|
    signedInvSeq_wilf_and_gf_b0b1_b0b0_b00_0b1.2.2.1.symm.trans <|
    signedInvSeq_wilf_and_gf_b0b1_b0b0_b00_0b1.2.1.symm⟩,
  ⟨0o1013, 0o2203, of_eq <|
    signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.1.trans <|
    signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.1.trans <|
    signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.2.1⟩,
  ⟨0o2031, 0o2203, of_eq <|
    signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.1.trans <|
    signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.2.1⟩,
  ⟨0o2103, 0o2203, of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.2.1⟩,
  ⟨0o1111, 0o2203, of_eq signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.2.2.1.symm⟩,
  ⟨0o2122, 0o2203, of_eq <|
    signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.2.2.2.1.symm.trans <|
    signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.2.2.1.symm⟩,
  ⟨0o2222, 0o2203, of_eq <|
    signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.2.2.2.2.1.symm.trans <|
    signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.2.2.2.1.symm.trans <|
    signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.2.2.1.symm⟩,
  ⟨0o2106, 0o1062, of_eq signedInvSeq_wilf_and_gf_b1b0_b0b0_0b1_00.1⟩,
  ⟨0o2051, 0o1106, of_eq signedInvSeq_wilf_and_gf_b1b0_b0b0_0b1_01.1.symm⟩,
  ⟨0o1114, 0o1026, of_eq signedInvSeq_wilf_and_gf_b1b0_b0b0_b00_01.1.symm⟩,
  ⟨0o2105, 0o2141, of_eq signedInvSeq_wilf_and_gf_b1b0_b0b1_0b1_00.1⟩,
  ⟨0o2025, 0o2205, of_eq signedInvSeq_wilf_and_gf_b1b0_b0b1_b00_00.1⟩,
  ⟨0o2241, 0o2205, of_eq signedInvSeq_wilf_and_gf_b1b0_b0b1_b00_00.2.1.symm⟩,
  ⟨0o2015, 0o1142, of_eq signedInvSeq_wilf_and_gf_b1b0_b0b1_b01_00.1⟩,
  ⟨0o0151, 0o0115, of_eq signedInvSeq_wilf_and_gf_b1b0_b0b1_b01_0b1.1.symm⟩,
  ⟨0o2007, 0o1015, of_eq signedInvSeq_wilf_and_gf_b1b0_b0b1_b0b0_00.1⟩,
  ⟨0o1051, 0o1015, of_eq signedInvSeq_wilf_and_gf_b1b0_b0b1_b0b0_00.2.1.symm⟩,
  ⟨0o2142, 0o1015, of_eq <|
    signedInvSeq_wilf_and_gf_b1b0_b0b1_b0b0_00.2.2.1.symm.trans <|
    signedInvSeq_wilf_and_gf_b1b0_b0b1_b0b0_00.2.1.symm⟩,
  ⟨0o0231, 0o0213, of_eq signedInvSeq_wilf_b0b1_b0b0_b01_0b0.symm⟩,
  ⟨0o0234, 0o0216, of_eq signedInvSeq_wilf_b1b0_b0b0_b01_0b0.1.symm⟩,
  ⟨0o0261, 0o0243, of_eq signedInvSeq_wilf_b1b0_b0b0_b01_0b0.2.1.symm⟩,
  ⟨0o0434, 0o0416, of_eq signedInvSeq_wilf_b1b0_b0b0_b01_0b0.2.2.symm⟩,
  ⟨0o0027, 0o0207, of_eq signedInvSeq_wilf_b1b0_b0b1_b0b0_b00.1⟩,
  ⟨0o0225, 0o0207, of_eq signedInvSeq_wilf_b1b0_b0b1_b0b0_b00.2.1.symm⟩,
  ⟨0o0360, 0o0207, of_eq <|
    signedInvSeq_wilf_b1b0_b0b1_b0b0_b00.2.2.symm.trans <|
    signedInvSeq_wilf_b1b0_b0b1_b0b0_b00.2.1.symm⟩,
  ⟨0o3410, 0o5210, (wilf_flip fun _ => false).trans wilf_7010⟩,
  ⟨0o7010, 0o5210, wilf_7010⟩,
  ⟨0o1430, 0o5210, (wilf_flip fun _ => false).trans wilf_5030⟩,
  ⟨0o5030, 0o5210, wilf_5030⟩,
  ⟨0o1610, 0o5210, wilf_flip fun _ => false⟩,
  ⟨0o6030, 0o1700, avoiders_6030.trans avoiders_1700.symm⟩,
  ⟨0o0701, 0o1700, avoiders_0701.trans avoiders_1700.symm⟩,
  ⟨0o0503, 0o1700, avoiders_0503.trans avoiders_1700.symm⟩,
  ⟨0o0702, 0o1700, avoiders_0702.trans avoiders_1700.symm⟩,
  ⟨0o2430, 0o0710, wilf_of_succ fun n => (avoiders_2430 n).trans (avoiders_0710 n).symm⟩,
  ⟨0o6210, 0o0710, wilf_of_succ fun n => (avoiders_2610 (.inr rfl) n).trans (avoiders_0710 n).symm⟩,
  ⟨0o2610, 0o0710, wilf_of_succ fun n => (avoiders_2610 (.inl rfl) n).trans (avoiders_0710 n).symm⟩,
  ⟨0o5041, 0o1441, wilf_of_succ fun n => by linarith [avoiders_5041 n, avoiders_1441 n]⟩,
  ⟨0o5005, 0o1441, wilf_of_succ fun n => by linarith [avoiders_5005 n, avoiders_1441 n]⟩,
  ⟨0o5300, 0o7100, wilf_7100.symm⟩,
  ⟨0o5600, 0o7400, wilf_7400.symm⟩,
  ⟨0o5410, 0o6600, funext fun n => (avoiders_5410 n).trans (avoiders_6600 n).symm⟩,
  ⟨0o4411, 0o4501, avoiders_4411.trans avoiders_4501.symm⟩,
  ⟨0o1450, 0o5050, wilf_flip fun _ => false⟩,
  ⟨0o5014, 0o1414, wilf_flip fun _ => false⟩]

/-- One code for each Wilf class of sets of four patterns, in increasing order of `key`. -/
private def reps : List ℕ := [0o3003, 0o2112, 0o2111, 0o2013, 0o1203, 0o1023, 0o2203, 0o1121,
  0o1031, 0o2023, 0o2032, 0o1222, 0o0311, 0o0132, 0o1221, 0o1032, 0o0131, 0o0303, 0o0213, 0o0232,
  0o0223, 0o0033, 0o1007, 0o1043, 0o3005, 0o1142, 0o1403, 0o1106, 0o2114, 0o0512, 0o0152, 0o2016,
  0o1015, 0o2403, 0o1025, 0o1241, 0o3006, 0o2052, 0o0116, 0o1205, 0o1105, 0o1026, 0o1242, 0o2043,
  0o1062, 0o1052, 0o0511, 0o1016, 0o2205, 0o2214, 0o1124, 0o0314, 0o0115, 0o0134, 0o0522, 0o0251,
  0o0350, 0o3014, 0o1206, 0o1034, 0o1602, 0o2242, 0o2141, 0o2026, 0o0521, 0o0252, 0o0710, 0o0611,
  0o0215, 0o3104, 0o1304, 0o3024, 0o1214, 0o2124, 0o2206, 0o2062, 0o2224, 0o0413, 0o0053, 0o0431,
  0o1700, 0o7100, 0o0262, 0o1224, 0o2304, 0o0324, 0o0216, 0o0270, 0o0243, 0o2340, 0o5210, 0o0036,
  0o0621, 0o0072, 0o0622, 0o0226, 0o3204, 0o0423, 0o0063, 0o0603, 0o0207, 0o1441, 0o1045, 0o1046,
  0o4114, 0o2405, 0o0514, 0o0154, 0o0550, 0o1442, 0o5006, 0o2054, 0o2414, 0o4015, 0o4106, 0o4501,
  0o1406, 0o1504, 0o2045, 0o0451, 0o0055, 0o0415, 0o0542, 0o1064, 0o1424, 0o2504, 0o0254, 0o0452,
  0o0524, 0o0056, 0o0506, 0o0146, 0o4007, 0o3044, 0o4016, 0o1244, 0o4205, 0o4034, 0o1414, 0o3404,
  0o2144, 0o2442, 0o6006, 0o2046, 0o4124, 0o2424, 0o0074, 0o0461, 0o0416, 0o0560, 0o2406, 0o5050,
  0o0641, 0o0425, 0o4025, 0o1604, 0o0443, 0o0344, 0o0614, 0o0704, 0o0164, 0o0470, 0o0245, 0o7400,
  0o0407, 0o2244, 0o4026, 0o4206, 0o2064, 0o0462, 0o4224, 0o0642, 0o2604, 0o0660, 0o0246, 0o6600,
  0o0426, 0o0606, 0o1444, 0o4405, 0o4054, 0o0454, 0o4045, 0o4144, 0o0544, 0o0445, 0o2444, 0o4046,
  0o4244, 0o0464, 0o4406, 0o0644, 0o4064, 0o0446, 0o4444]

/-! ### Every set of four patterns is equivalent to a listed one -/

/-- The set of the numbers in a list, as the binary digits of one number. -/
private def mask (l : List ℕ) : ℕ := l.foldr (fun m s => 2 ^ m ||| s) 0

private lemma mem_of_testBit_mask {l : List ℕ} {m : ℕ} (h : (mask l).testBit m = true) :
    m ∈ l := by
  induction l with
  | nil => simp [mask] at h
  | cons a l ih =>
    simp only [mask, List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    exact h.elim (fun h => h ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (ih h)

/-- The code with barred and unbarred letters exchanged: its octal digits are reversed. -/
private def swapBars (m : ℕ) : ℕ :=
  Nat.ofBits fun i : Fin 12 => m.testBit (9 - 3 * (i / 3) + i % 3)

private lemma testBit_swapBars (m : ℕ) (o : Ordering) (a b : Bool) :
    (swapBars m).testBit (idx o a b) = m.testBit (idx o (!a) !b) := by
  rw [swapBars, Nat.testBit_ofBits_lt _ _ (idx_lt o a b)]
  cases o <;> cases a <;> cases b <;> simp [idx]

private lemma wilf_swapBars (m : ℕ) : avoiders (swapBars m) = avoiders m := by
  funext n
  rw [avoiders_eq, avoiders_eq]
  exact cnt_flip (fun _ => true) (by simp) fun x a y b _ _ => by simp [Ok, testBit_swapBars]

private lemma covered : ∀ s ∈ powersetCard 4 (range 12),
    (mask (reps ++ links.map Link.src)).testBit (∑ i ∈ s, 2 ^ i) = true ∨
      (mask (reps ++ links.map Link.src)).testBit (swapBars (∑ i ∈ s, 2 ^ i)) = true := by
  decide +kernel

private lemma tgt_mem : ∀ l ∈ links, l.tgt ∈ reps := by decide +kernel

private lemma card_patterns : ∀ m ∈ reps, (patterns m).card = 4 := by decide +kernel

private lemma exists_mem_reps {B : Finset SignedPattern2} (hB : B.card = 4) :
    ∃ m ∈ reps, signedInvAvoidCount B = avoiders m := by
  have key (m : ℕ) (h : (mask (reps ++ links.map Link.src)).testBit m = true) :
      ∃ r ∈ reps, avoiders m = avoiders r := by
    rcases List.mem_append.1 (mem_of_testBit_mask h) with h | h
    · exact ⟨m, h, rfl⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
      exact ⟨l.tgt, tgt_mem l hl, l.wilf⟩
  let e : SignedPattern2 ↪ ℕ := ⟨fun q => idx q.ord q.bar₁ q.bar₂, by
    rintro ⟨o, a, b⟩ ⟨o', a', b'⟩
    revert o a b o' a' b'
    decide⟩
  have hm : patterns (∑ i ∈ B.map e, 2 ^ i) = B := by
    ext q
    rw [patterns, mem_filter, ← Nat.mem_bitIndices, ← List.mem_toFinset,
      toFinset_bitIndices_sum_two_pow]
    exact (and_iff_right (mem_univ q)).trans (mem_map' e)
  have h := covered (B.map e) (mem_powersetCard.2 ⟨fun i hi => ?_, by rw [card_map, hB]⟩)
  · rw [← hm]
    change ∃ m ∈ reps, avoiders (∑ i ∈ B.map e, 2 ^ i) = avoiders m
    exact h.elim (key _) fun h => wilf_swapBars _ ▸ key _ h
  · obtain ⟨q, _, rfl⟩ := mem_map.1 hi
    exact mem_range.2 (idx_lt _ _ _)

/-! ### The listed sets are pairwise inequivalent

The numbers of avoiders are computed by `decide +kernel`. The functions below apply operations on
`Nat` and `Nat.rec` directly, which the kernel evaluates much faster than their usual notation. -/

/-- The binary digit `7 * (8 * x + d) + y` tells whether the magnitude `y` may follow `x` when the
octal digit `d` lists the forbidden comparisons. -/
private def allowTable : ℕ := Nat.ofBits fun i : Fin 392 =>
  !(i.val / 7 % 8).testBit (idx (compare (i.val / 56) (i.val % 7)) true true)

/-- The magnitudes in `s` that may follow `x` when the octal digit `d` lists the forbidden
comparisons; sets of magnitudes below `7` are given by their binary digits. -/
private def allow (s x d : ℕ) : ℕ :=
  Nat.land s (Nat.shiftRight allowTable (Nat.mul 7 (Nat.add (Nat.mul 8 x) d)))

/-- The value `v` if `x` is in `s`, and `0` otherwise. -/
private def select (s x v : ℕ) : ℕ := Nat.rec 0 (fun _ _ => v) (Nat.mod (Nat.shiftRight s x) 2)

/-- The number of continuations with `n` letters, the first at position `p`, for the code with
octal digits `a`, `b`, `c`, `d`, when `s` and `t` are the magnitudes that may still occur without
and with a bar. -/
private def fastCnt (a b c d n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ _ => 1) (fun _ ih p s t => Nat.rec 0 (fun x r => Nat.add r (Nat.add
    (select s x (ih (Nat.succ p) (allow s x a) (allow t x b)))
    (select t x (ih (Nat.succ p) (allow s x c) (allow t x d))))) (Nat.succ p)) n

private lemma testBit_allow {s x y d : ℕ} (hx : x < 7) (hy : y < 7) (hd : d < 8) :
    (allow s x d).testBit y = (s.testBit y && !d.testBit (idx (compare x y) true true)) := by
  have h : 7 * (8 * x + d) + y < 392 := by omega
  change (s &&& (allowTable >>> (7 * (8 * x + d)))).testBit y = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, allowTable, Nat.testBit_ofBits_lt _ _ h]
  dsimp only
  rw [show (7 * (8 * x + d) + y) / 7 % 8 = d by omega,
    show (7 * (8 * x + d) + y) / 56 = x by omega, show (7 * (8 * x + d) + y) % 7 = y by omega]

private lemma select_eq (s x v : ℕ) : select s x v = if s.testBit x then v else 0 := by
  have h : s.testBit x = decide ((s >>> x) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rw [select, show Nat.mod (Nat.shiftRight s x) 2 = (s >>> x) % 2 from rfl, h]
  rcases Nat.mod_two_eq_zero_or_one (s >>> x) with h | h <;> simp [h]

private lemma fastCnt_eq (m n : ℕ) : ∀ {p s t : ℕ} {S : ℕ → Bool → Prop}, n + p ≤ 7 →
    (∀ y < 7, S y false ↔ s.testBit y = true) → (∀ y < 7, S y true ↔ t.testBit y = true) →
    fastCnt (m / 512 % 8) (m / 64 % 8) (m / 8 % 8) (m % 8) n p s t = cnt m n p S := by
  classical
  have hrec (f : ℕ → ℕ) (k : ℕ) : Nat.rec 0 (fun x r => Nat.add r (f x)) k =
      ∑ x ∈ range k, f x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [sum_range_succ, ← ih]; rfl
  have hdig (k x y : ℕ) (a b : Bool) (hk : idx .lt a b = k) :
      Ok m x a y b ↔ (!(m / 2 ^ k % 2 ^ 3).testBit (idx (compare x y) true true)) = true := by
    have h : idx (compare x y) true true < 3 := by cases compare x y <;> decide
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true h, Bool.true_and,
      Bool.not_eq_true', Ok, ← hk]
    cases compare x y <;> cases a <;> cases b <;> rfl
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro p s t S hp hs ht
    have hstep (a b c d : ℕ) : fastCnt a b c d (n + 1) p s t = ∑ x ∈ range (p + 1),
        (select s x (fastCnt a b c d n (p + 1) (allow s x a) (allow t x b)) +
          select t x (fastCnt a b c d n (p + 1) (allow s x c) (allow t x d))) := by
      rw [← hrec]; rfl
    rw [hstep, cnt]
    refine sum_congr rfl fun x hx => ?_
    have hx : x < 7 := by have := mem_range.1 hx; omega
    rw [Fintype.sum_bool, add_comm, select_eq, select_eq]
    refine congrArg₂ _ (ite_congr (propext (ht x hx).symm) (fun _ => ?_) fun _ => rfl)
      (ite_congr (propext (hs x hx).symm) (fun _ => ?_) fun _ => rfl)
    · refine ih (by omega) (fun y hy => ?_) fun y hy => ?_
      · rw [testBit_allow hx hy (Nat.mod_lt _ (by decide)), Bool.and_eq_true, ← hs y hy]
        exact and_congr_right fun _ => hdig 3 x y true false rfl
      · rw [testBit_allow hx hy (Nat.mod_lt _ (by decide)), Bool.and_eq_true, ← ht y hy]
        exact and_congr_right fun _ => (hdig 0 x y true true rfl).trans (by simp)
    · refine ih (by omega) (fun y hy => ?_) fun y hy => ?_
      · rw [testBit_allow hx hy (Nat.mod_lt _ (by decide)), Bool.and_eq_true, ← hs y hy]
        exact and_congr_right fun _ => hdig 9 x y false false rfl
      · rw [testBit_allow hx hy (Nat.mod_lt _ (by decide)), Bool.and_eq_true, ← ht y hy]
        exact and_congr_right fun _ => hdig 6 x y false true rfl

/-- The numbers of avoiders of lengths two to seven. -/
private def key (m : ℕ) : List ℕ := (List.range 6).map fun n =>
  fastCnt (Nat.mod (Nat.div m 512) 8) (Nat.mod (Nat.div m 64) 8) (Nat.mod (Nat.div m 8) 8)
    (Nat.mod m 8) (n + 2) 0 127 127

private lemma key_eq (m : ℕ) : key m = (List.range 6).map fun n => avoiders m (n + 2) := by
  refine List.map_congr_left fun n hn => ?_
  rw [avoiders_eq]
  have h : ∀ y < 7, (127 : ℕ).testBit y = true := by decide
  exact fastCnt_eq m (n + 2) (by have := List.mem_range.1 hn; omega)
    (fun y hy => by simp [h y hy]) fun y hy => by simp [h y hy]

private lemma isChain_key : (reps.map key).IsChain (· < ·) := by decide +kernel

private lemma nodup_key : (reps.map key).Nodup := isChain_key.pairwise.imp ne_of_lt

end MetaMathlibExt.SignedWilfClassCountFour

namespace MetaMathlibExt

open SignedWilfClassCountFour in
/-- **Signed Wilf classes of sets of four patterns.** The number $\mathrm{sw}_4$ of
Wilf-equivalence classes among the sets of $4$ length-2 signed patterns is $195$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 10 (`integers-2026-A74-thm-10`). -/
public theorem signedWilfClassCount_four :
    signedWilfClassCount 4 = 195 := by
  have himg : (fun B => signedInvAvoidCount B) '' {B : Finset SignedPattern2 | B.card = 4} =
      avoiders '' {m | m ∈ reps} := by
    ext f
    constructor
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨m, hm, h⟩ := exists_mem_reps hB
      exact ⟨m, hm, h.symm⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨patterns m, card_patterns m hm, rfl⟩
  have hinj : Set.InjOn avoiders {m | m ∈ reps} := fun m hm m' hm' h =>
    List.inj_on_of_nodup_map nodup_key hm hm' (by rw [key_eq, key_eq, h])
  rw [signedWilfClassCount, himg, hinj.ncard_image, ← List.coe_toFinset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup nodup_key.of_map]
  rfl

end MetaMathlibExt
