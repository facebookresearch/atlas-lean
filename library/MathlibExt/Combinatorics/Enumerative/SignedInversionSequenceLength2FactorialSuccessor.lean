/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Logic.Equiv.Option
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Prod.Lex.Basic

/-!
# Eight triples of signed patterns with factorial-successor counts

We count the avoiders in Mansour and Safadi's Lemma 8 directly. In six cases
an unsigned inversion sequence has one signing for each index or the empty
choice. In the remaining two cases only zero can be barred, so each position
has one extra choice of digit.

## References

* Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2 Signed
  Patterns*, INTEGERS 26 (2026), Article A74, Lemma 8, pp. 15–17.
  <https://math.colgate.edu/~integers/aa74/aa74.pdf>
-/

namespace MetaMathlibExt

open Nat

namespace SignedInvFactorialSuccessor

private abbrev Entry := ℕ × Bool
private abbrev Digits (n : ℕ) := (i : Fin n) → Fin (i.val + 1)

private abbrev Avoiders (B : Finset SignedPattern2) (n : ℕ) :=
  {e : Fin n → Entry // (∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ B, ¬ SignedInvSeqContains e p}

private theorem avoids_iff_pair {B : Finset SignedPattern2} {n : ℕ} (e : Fin n → Entry) :
    (∀ p ∈ B, ¬ SignedInvSeqContains e p) ↔
      ∀ i j, i < j → ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ ∉ B := by
  constructor
  · intro h i j hij hm
    exact h _ hm ⟨i, j, hij, rfl, rfl, rfl⟩
  · rintro h p hp ⟨i, j, hij, h₁, h₂, h₃⟩
    exact h i j hij (by simpa only [h₁, h₂, h₃] using hp)

private theorem card_digits (n : ℕ) : Nat.card (Digits n) = n ! := by
  rw [Nat.card_pi]
  simp only [Nat.card_fin]
  rw [Fin.prod_univ_eq_prod_range fun i => i + 1, Finset.prod_range_add_one_eq_factorial]

private def signedWord {n : ℕ} (a : Digits n) (bars : Fin n → Bool) (i : Fin n) : Entry :=
  ((a i).val, bars i)

-- A signing parametrized by an optional position has the factorial-successor count as soon as
-- the parameter is uniquely recoverable and every avoider of the given magnitudes is represented.
private theorem count_of_signing {B : Finset SignedPattern2} {n : ℕ}
    (bars : Digits n → Option (Fin n) → Fin n → Bool)
    (hAvoid : ∀ a k, ∀ p ∈ B, ¬ SignedInvSeqContains (signedWord a (bars a k)) p)
    (hInj : ∀ a, Function.Injective (bars a))
    (hCover : ∀ e : Avoiders B n, ∃ k, ∀ i,
      bars (fun j => ⟨(e.val j).1, Nat.lt_succ_of_le (e.property.1 j)⟩) k i = (e.val i).2) :
    signedInvAvoidCount B n = (n + 1)! := by
  let f : Digits n × Option (Fin n) → Avoiders B n :=
    fun ⟨a, k⟩ => ⟨signedWord a (bars a k), fun i => Nat.le_of_lt_succ (a i).isLt, hAvoid a k⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, k⟩ ⟨b, l⟩ he
      have hw : signedWord a (bars a k) = signedWord b (bars b l) := congrArg Subtype.val he
      have hab : a = b := funext fun i => Fin.ext (congrArg (fun w => (w i).1) hw)
      subst b
      exact Prod.ext rfl (hInj a (funext fun i => congrArg (fun w => (w i).2) hw))
    · intro e
      obtain ⟨k, hk⟩ := hCover e
      exact ⟨⟨fun j => ⟨(e.val j).1, Nat.lt_succ_of_le (e.property.1 j)⟩, k⟩,
        Subtype.ext (funext fun i => Prod.ext rfl (hk i))⟩
  rw [signedInvAvoidCount_eq_card, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod,
    card_digits, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin,
    Nat.factorial_succ, Nat.mul_comm]

-- A cut in a single fiber. The order distinguishes positions, even if their magnitudes agree.
private def FiberCut {n : ℕ} {α β : Type*} [LinearOrder β]
    (fiber : Fin n → α) (key : Fin n → β) (bars : Fin n → Bool) : Prop :=
  (∀ i j, bars i = true → bars j = true → fiber i = fiber j) ∧
    ∀ i j, bars j = true → fiber i = fiber j → key i ≤ key j → bars i = true

private noncomputable def cutBars {n : ℕ} {α β : Type*} [LinearOrder β]
    (fiber : Fin n → α) (key : Fin n → β) (pivot : Option (Fin n)) (i : Fin n) : Bool := by
  classical
  exact pivot.elim false fun j => decide (fiber i = fiber j ∧ key i ≤ key j)

private theorem cutBars_some {n : ℕ} {α β : Type*} [LinearOrder β]
    (fiber : Fin n → α) (key : Fin n → β) (i j : Fin n) :
    cutBars fiber key (some j) i = true ↔ fiber i = fiber j ∧ key i ≤ key j := by
  classical
  simp [cutBars]

private theorem cutBars_none {n : ℕ} {α β : Type*} [LinearOrder β]
    (fiber : Fin n → α) (key : Fin n → β) (i : Fin n) : cutBars fiber key none i = false := rfl

private theorem cutBars_spec {n : ℕ} {α β : Type*} [LinearOrder β]
    (fiber : Fin n → α) (key : Fin n → β) (pivot : Option (Fin n)) :
    FiberCut fiber key (cutBars fiber key pivot) := by
  cases pivot with
  | none => simp [FiberCut, cutBars_none]
  | some j =>
    simp only [FiberCut, cutBars_some]
    exact ⟨fun i k hi hk => hi.1.trans hk.1.symm,
      fun i k hk hf hle => ⟨hf.trans hk.1, hle.trans hk.2⟩⟩

private theorem cutBars_injective {n : ℕ} {α β : Type*} [LinearOrder β]
    (fiber : Fin n → α) {key : Fin n → β} (hkey : Function.Injective key) :
    Function.Injective (cutBars fiber key) := by
  intro p q hpq
  have bar (i : Fin n) : cutBars fiber key (some i) i = true :=
    (cutBars_some fiber key i i).mpr ⟨rfl, le_rfl⟩
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some j => simpa [cutBars_none, bar j] using congrFun hpq j
  | some i =>
    cases q with
    | none => simpa [cutBars_none, bar i] using congrFun hpq i
    | some j =>
      have hi : cutBars fiber key (some j) i = true := (congrFun hpq i).symm.trans (bar i)
      have hj : cutBars fiber key (some i) j = true := (congrFun hpq j).trans (bar j)
      exact congrArg some (hkey (le_antisymm ((cutBars_some fiber key i j).mp hi).2
        ((cutBars_some fiber key j i).mp hj).2))

private theorem exists_cutBars {n : ℕ} {α β : Type*} [LinearOrder β]
    {fiber : Fin n → α} {key : Fin n → β} {bars : Fin n → Bool}
    (h : FiberCut fiber key bars) : ∃ pivot, ∀ i, cutBars fiber key pivot i = bars i := by
  let s : Finset (Fin n) := Finset.univ.filter fun i => bars i = true
  have hs (i : Fin n) : i ∈ s ↔ bars i = true := by simp [s]
  by_cases hnonempty : s.Nonempty
  · obtain ⟨k, hk, hmax⟩ := s.exists_max_image key hnonempty
    refine ⟨some k, fun i => ?_⟩
    have hiff : cutBars fiber key (some k) i = true ↔ bars i = true :=
      (cutBars_some fiber key i k).trans ⟨fun hi => h.2 i k ((hs k).mp hk) hi.1 hi.2,
        fun hi => ⟨h.1 i k hi ((hs k).mp hk), hmax i ((hs i).mpr hi)⟩⟩
    cases ha : cutBars fiber key (some k) i <;> cases hb : bars i <;> simp_all
  · refine ⟨none, fun i => ?_⟩
    rw [cutBars_none]
    cases hb : bars i with
    | false => rfl
    | true => exact (hnonempty ⟨i, (hs i).mpr hb⟩).elim

private theorem count_of_fiberCut {B : Finset SignedPattern2} {n : ℕ}
    {α β : Type*} [LinearOrder β]
    (fiber : Digits n → Fin n → α) (key : Digits n → Fin n → β)
    (hkey : ∀ a, Function.Injective (key a))
    (h : ∀ (a : Digits n) (bars : Fin n → Bool),
      (∀ p ∈ B, ¬ SignedInvSeqContains (fun i => ((a i).val, bars i)) p) ↔
        FiberCut (fiber a) (key a) bars) : signedInvAvoidCount B n = (n + 1)! := by
  apply count_of_signing (fun a => cutBars (fiber a) (key a))
  · intro a k
    exact (h a _).mpr (cutBars_spec (fiber a) (key a) k)
  · exact fun a => cutBars_injective (fiber a) (hkey a)
  · intro e
    let a : Digits n := fun i => ⟨(e.val i).1, Nat.lt_succ_of_le (e.property.1 i)⟩
    have he : (fun i => ((a i).val, (e.val i).2)) = e.val := funext fun i => Prod.eta _
    exact exists_cutBars ((h a _).mp (he.symm ▸ e.property.2))

-- In index order a cut allows two bars only in the same fiber. A mixed pair in the same fiber
-- is admissible exactly when the barred position precedes the unbarred position in key order.
private theorem fiberCut_iff_pair {n : ℕ} {α β : Type*} [LinearOrder β]
    (fiber : Fin n → α) (key : Fin n → β) (bars : Fin n → Bool) :
    FiberCut fiber key bars ↔ ∀ i j, i < j →
      (bars i = true → bars j = true → fiber i = fiber j) ∧
      (bars i = true → bars j = false → fiber i = fiber j → key i < key j) ∧
      (bars i = false → bars j = true → fiber i = fiber j → key j < key i) := by
  constructor
  · intro h i j _
    refine ⟨h.1 i j, ?_, ?_⟩
    · intro hi hj hf
      exact lt_of_not_ge fun hle => Bool.false_ne_true (hj.symm.trans (h.2 j i hi hf.symm hle))
    · intro hi hj hf
      exact lt_of_not_ge fun hle => Bool.false_ne_true (hi.symm.trans (h.2 i j hj hf hle))
  · intro h
    constructor
    · intro i j hi hj
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (h i j hij).1 hi hj
      · rfl
      · exact ((h j i hji).1 hj hi).symm
    · intro i j hj hf hle
      cases hi : bars i with
      | true => rfl
      | false =>
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact (((h i j hij).2.2 hi hj hf).not_ge hle).elim
        · exact (Bool.false_ne_true (hi.symm.trans hj)).elim
        · exact (((h j i hji).2.1 hj hi hf.symm).not_ge hle).elim

/-- For a fiber assignment `fiber` and keys `key` in a linear order, assume `key a` is injective
for every digit sequence `a`. If for every `a`, bar assignment `bars`, and pair `i < j`, the
signed pattern realized by `i, j` lies outside `B` exactly when the pairwise condition of
`fiberCut_iff_pair` holds for `fiber a`, `key a`, and `bars`, then
`signedInvAvoidCount B n = (n + 1)!`. -/
private theorem count_of_fiberCut_pair {B : Finset SignedPattern2} {n : ℕ}
    {α β : Type*} [LinearOrder β]
    (fiber : Digits n → Fin n → α) (key : Digits n → Fin n → β)
    (hkey : ∀ a, Function.Injective (key a))
    (h : ∀ (a : Digits n) (bars : Fin n → Bool) (i j : Fin n), i < j →
      (⟨compare (a i).val (a j).val, bars i, bars j⟩ ∉ B ↔
        (bars i = true → bars j = true → fiber a i = fiber a j) ∧
        (bars i = true → bars j = false → fiber a i = fiber a j → key a i < key a j) ∧
        (bars i = false → bars j = true → fiber a i = fiber a j → key a j < key a i))) :
    signedInvAvoidCount B n = (n + 1)! := by
  apply count_of_fiberCut fiber key hkey
  intro a bars
  rw [avoids_iff_pair, fiberCut_iff_pair]
  exact forall_congr' fun i => forall_congr' fun j => imp_congr_right (h a bars i j)

private theorem singleBar (n : ℕ) :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩} n =
      (n + 1)! := by
  apply count_of_fiberCut_pair (fun _ i => i) (fun _ i => i) (fun _ => Function.injective_id)
  intro a b i j hij
  cases b i <;> cases b j <;>
    simp [hij, hij.ne, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt]
  omega

private theorem equalBars (n : ℕ) (right : Bool) :
    signedInvAvoidCount
      {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, right, !right⟩} n = (n + 1)! := by
  cases right with
  | false =>
    apply count_of_fiberCut_pair (fun a i => (a i).val) (fun _ i => i)
      (fun _ => Function.injective_id)
    intro a b i j hij
    cases b i <;> cases b j <;>
      simp [hij, hij.not_gt, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt]
    omega
  | true =>
    apply count_of_fiberCut_pair (fun a i => (a i).val) (fun _ => OrderDual.toDual)
      (fun _ => OrderDual.toDual.injective)
    intro a b i j hij
    cases b i <;> cases b j <;>
      simp [hij, hij.not_gt, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt]
    omega

private theorem suffixBars (n : ℕ) :
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩} n =
      (n + 1)! := by
  apply count_of_fiberCut_pair (fun _ _ => ()) (fun _ => OrderDual.toDual)
    (fun _ => OrderDual.toDual.injective)
  intro a b i j hij
  cases b i <;> cases b j <;>
    simp [hij, hij.not_gt, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt]
  omega

-- The two different tie orders on equal digits determine which of the two mixed equal
-- patterns is forbidden. The primary order in either key is by magnitude.
private theorem magnitudeTies (n : ℕ) (right : Bool) :
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.eq, right, !right⟩, ⟨.lt, false, true⟩} n =
      (n + 1)! := by
  cases right with
  | false =>
    let key (a : Digits n) (i : Fin n) : ℕ ×ₗ Fin n := toLex ((a i).val, i)
    have hkey (a : Digits n) : Function.Injective (key a) := fun _ _ he =>
      congrArg (fun p => (ofLex p).2) he
    apply count_of_fiberCut_pair (fun _ _ => ()) key hkey
    intro a b i j hij
    cases b i <;> cases b j <;>
      simp [hij, hij.not_gt, key, Prod.Lex.toLex_lt_toLex, SignedPattern2.mk.injEq,
        compare_lt_iff_lt, compare_gt_iff_gt] <;> omega
  | true =>
    let key (a : Digits n) (i : Fin n) : ℕ ×ₗ (Fin n)ᵒᵈ :=
      toLex ((a i).val, OrderDual.toDual i)
    have hkey (a : Digits n) : Function.Injective (key a) := fun _ _ he =>
      OrderDual.toDual.injective (congrArg (fun p => (ofLex p).2) he)
    apply count_of_fiberCut_pair (fun _ _ => ()) key hkey
    intro a b i j hij
    cases b i <;> cases b j <;>
      simp [hij, hij.not_gt, key, Prod.Lex.toLex_lt_toLex, SignedPattern2.mk.injEq,
        compare_lt_iff_lt, compare_gt_iff_gt] <;> omega

private abbrev zeroPatterns (mixed : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, !mixed⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩}

-- A bar on a positive digit would have an earlier smaller digit at position zero. In
-- either class the two forbidden increasing patterns cover both signs of that first digit.
private theorem avoids_zeroPatterns_iff {n : ℕ} (mixed : Bool) (e : Fin n → Entry)
    (bound : ∀ i, (e i).1 ≤ i.val) :
    (∀ p ∈ zeroPatterns mixed, ¬ SignedInvSeqContains e p) ↔
      ∀ i, (e i).2 = true → (e i).1 = 0 := by
  rw [avoids_iff_pair]
  constructor
  · intro h i hi
    by_contra hpos
    have hi_pos : 0 < (e i).1 := Nat.pos_of_ne_zero hpos
    have hi_index : 0 < i.val := hi_pos.trans_le (bound i)
    let z : Fin n := ⟨0, hi_index.trans i.isLt⟩
    have hz : (e z).1 = 0 := Nat.le_zero.mp (bound z)
    have hz_lt_i : z < i := Fin.lt_def.mpr hi_index
    have hcmp : compare (e z).1 (e i).1 = .lt := compare_lt_iff_lt.mpr (hz ▸ hi_pos)
    apply h z i hz_lt_i
    cases (e z).2 <;> simp [zeroPatterns, hcmp, hi]
  · intro h i j _
    have hi := h i
    have hj := h j
    cases mixed <;> cases hb : (e i).2 <;> cases hc : (e j).2 <;>
      simp_all [zeroPatterns, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt]

private theorem count_zeroPatterns (n : ℕ) (mixed : Bool) :
    signedInvAvoidCount (zeroPatterns mixed) n = (n + 1)! := by
  let α := (i : Fin n) → Fin (i.val + 2)
  let encode (e : Avoiders (zeroPatterns mixed) n) : α := fun i =>
    if (e.val i).2 = true then 0 else ⟨(e.val i).1 + 1, by have := e.property.1 i; omega⟩
  let word (a : α) (i : Fin n) : Entry := ((a i).val - 1, decide ((a i).val = 0))
  have bound (a : α) (i : Fin n) : (word a i).1 ≤ i.val := by
    change (a i).val - 1 ≤ i.val
    have := (a i).isLt
    omega
  have good (a : α) : ∀ i, (word a i).2 = true → (word a i).1 = 0 := by
    intro i hi
    simp_all [word]
  let decode (a : α) : Avoiders (zeroPatterns mixed) n :=
    ⟨word a, bound a, (avoids_zeroPatterns_iff mixed _ (bound a)).mpr (good a)⟩
  let eqv : Avoiders (zeroPatterns mixed) n ≃ α :=
    { toFun := encode
      invFun := decode
      left_inv := fun e => by
        apply Subtype.ext
        funext i
        have hg := (avoids_zeroPatterns_iff mixed e.val e.property.1).mp e.property.2 i
        cases h : (e.val i).2 <;> apply Prod.ext <;> simp_all [decode, word, encode]
      right_inv := fun a => by
        funext i
        apply Fin.ext
        by_cases h : (a i).val = 0
        · have hz : a i = 0 := Fin.ext h
          simp [encode, decode, word, hz]
        · have hn : a i ≠ 0 := fun hz => h (congrArg Fin.val hz)
          simp [encode, decode, word, hn]
          omega }
  rw [signedInvAvoidCount_eq_card, Nat.card_congr eqv]
  change Nat.card ((i : Fin n) → Fin (i.val + 2)) = (n + 1)!
  rw [Nat.card_pi]
  simp only [Nat.card_fin]
  rw [Fin.prod_univ_eq_prod_range fun i => i + 2, ← Finset.prod_range_add_one_eq_factorial]
  simp [Finset.prod_range_succ']

end SignedInvFactorialSuccessor

/-- **Eight signed-pattern triples with (n + 1)! avoiders (Lemma 8).** Write a length-2 signed
pattern as $\tau_1\tau_2$, where $00$, $01$ and $10$ record whether $|\tau_1|$ is equal to, smaller
than or larger than $|\tau_2|$ and a bar marks a barred letter, and write $|\bar I_n(B)|$ for the
number of signed inversion sequences of length $n$ avoiding every pattern of a set $B$ of such
patterns. For every $n \ge 0$ and each of the eight sets
$B = \lbrace \bar 1\bar 0, \bar 0\bar 1, \bar 0\bar 0 \rbrace$,
$\lbrace \bar 1\bar 0, \bar 0\bar 1, \bar 0 0 \rbrace$,
$\lbrace \bar 1\bar 0, \bar 0\bar 1, 0\bar 1 \rbrace$,
$\lbrace \bar 1 0, \bar 0\bar 1, 0\bar 1 \rbrace$,
$\lbrace \bar 1 0, \bar 0 0, \bar 0 1 \rbrace$,
$\lbrace \bar 1\bar 0, \bar 0\bar 1, 0\bar 0 \rbrace$,
$\lbrace \bar 1 0, \bar 0 0, 0\bar 1 \rbrace$ and
$\lbrace \bar 1 0, 0\bar 0, 0\bar 1 \rbrace$, we have $|\bar I_n(B)| = (n+1)!$.

The source prints an unbarred $I_n$ in parts (iii) and (iv); it is read as $\bar I_n$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Lemma 8 (`integers-2026-A74-lem-8`). -/
public theorem signedInvAvoidCount_eq_factorial_succ :
    ∀ n,
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩} n = (n + 1)! ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩} n = (n + 1)! ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩} n = (n + 1)! ∧
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩} n = (n + 1)! ∧
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩} n = (n + 1)! ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, false, true⟩} n = (n + 1)! ∧
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩} n = (n + 1)! ∧
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.eq, false, true⟩, ⟨.lt, false, true⟩} n = (n + 1)!
    := by
  intro n
  exact ⟨SignedInvFactorialSuccessor.singleBar n, SignedInvFactorialSuccessor.equalBars n true,
    SignedInvFactorialSuccessor.count_zeroPatterns n false,
    SignedInvFactorialSuccessor.count_zeroPatterns n true, SignedInvFactorialSuccessor.suffixBars n,
    SignedInvFactorialSuccessor.equalBars n false, SignedInvFactorialSuccessor.magnitudeTies n true,
    SignedInvFactorialSuccessor.magnitudeTies n false⟩

end MetaMathlibExt
