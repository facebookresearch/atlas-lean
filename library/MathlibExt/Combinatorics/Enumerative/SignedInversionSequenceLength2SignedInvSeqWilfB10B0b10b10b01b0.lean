/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2BarredPrefix
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2BarredSuffix
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC3
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC38
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC45
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2FactorialSuccessor
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2FirstBarCount
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2FirstBars
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2Harmonic
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2LastBars
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2MarkingWilf
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SuffixBars
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2TwoFactorial
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndCountB0b0B000b1
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B010b1
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB0b1B0b0B010b0
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B000b101
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b1B0b0B00
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b00b101
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b0B0001
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b0B01
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0000
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b10b100
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0001
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b0B0101
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b00b100
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0b000
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B00B010b01b0
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b0B010b0
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b0B000b1
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b00b101
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b0B00B0101

/-!
# Seven Wilf-equivalent sets of five signed patterns

This module proves `signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0`, Theorem 14 of Toufik Mansour and
Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2 Signed Patterns*, INTEGERS 26
(2026), Article A74: the seven sets `B₁, …, B₇` of five length-2 signed patterns are
Wilf-equivalent.

All seven counts equal `∑_{k ≤ n} n! / (n - k)!`.

* For `B₁`, `B₂`, `B₄`, `B₅` and `B₆`, an avoider of length `n + 1` either ends in an arbitrary
  unbarred letter appended to an avoider of length `n`, or is one forced word. This gives the
  recurrence `a(n + 1) = (n + 1) a(n) + 1`.
* For `B₃` and `B₇`, the avoiders whose barred magnitudes form a set `V ⊆ {0, …, n - 1}` number
  `(n - |V|)!`. For `B₇` the barred letters form an increasing suffix. For `B₃` one counts the
  avoiders that also miss a set `E` of magnitudes, by removing the last letter. The count is a
  product over the unbarred magnitudes `x < n`, and each factor is the number of magnitudes
  `y ≤ x` lying in neither `V` nor `E`.
-/

namespace MetaMathlibExt

open Nat PowerSeries

@[expose] public section

namespace signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0

private abbrev Entry := ℕ × Bool

private def Bounded {n : ℕ} (e : Fin n → Entry) : Prop :=
  ∀ i, (e i).1 ≤ i.val

private def AllPairs {n : ℕ} (R : Entry → Entry → Prop) (e : Fin n → Entry) : Prop :=
  ∀ i j, i < j → R (e i) (e j)

private abbrev Avoiders (R : Entry → Entry → Prop) (n : ℕ) :=
  {e : Fin n → Entry // Bounded e ∧ AllPairs R e}

private theorem avoids_iff {n : ℕ} (B : Finset SignedPattern2) (R : Entry → Entry → Prop)
    (pair : ∀ x y : Entry, ⟨compare x.1 y.1, x.2, y.2⟩ ∉ B ↔ R x y) (e : Fin n → Entry) :
    (∀ p ∈ B, ¬ SignedInvSeqContains e p) ↔ AllPairs R e := by
  constructor
  · intro h i j hij
    exact (pair _ _).mp fun hm => h _ hm ⟨i, j, hij, rfl, rfl, rfl⟩
  · rintro h p hm ⟨i, j, hij, ho, hs, ht⟩
    apply (pair _ _).mpr (h i j hij)
    cases p
    simpa only [ho, hs, ht] using hm

private theorem count_eq_card (B : Finset SignedPattern2) (R : Entry → Entry → Prop)
    (pair : ∀ x y : Entry, ⟨compare x.1 y.1, x.2, y.2⟩ ∉ B ↔ R x y) (n : ℕ) :
    signedInvAvoidCount B n = Nat.card (Avoiders R n) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun e => and_congr_right' (avoids_iff B R pair e))

/-! ### Appending a last entry -/

private def push {n : ℕ} (f : Fin n → Entry) (x : Entry) : Fin (n + 1) → Entry :=
  Fin.snoc f x

private def pop {n : ℕ} (e : Fin (n + 1) → Entry) : Fin n → Entry :=
  Fin.init e

@[simp] private theorem push_castSucc {n : ℕ} (f : Fin n → Entry) (x : Entry) (i : Fin n) :
    push f x i.castSucc = f i :=
  Fin.snoc_castSucc (α := fun _ => Entry) ..

@[simp] private theorem push_last {n : ℕ} (f : Fin n → Entry) (x : Entry) :
    push f x (Fin.last n) = x :=
  Fin.snoc_last (α := fun _ => Entry) ..

private theorem pop_push {n : ℕ} (f : Fin n → Entry) (x : Entry) : pop (push f x) = f :=
  Fin.init_snoc (α := fun _ => Entry) ..

private theorem push_pop {n : ℕ} (e : Fin (n + 1) → Entry) : push (pop e) (e (Fin.last n)) = e :=
  Fin.snoc_init_self (α := fun _ => Entry) e

private theorem bounded_push {n : ℕ} (f : Fin n → Entry) (x : Entry) :
    Bounded (push f x) ↔ Bounded f ∧ x.1 ≤ n := by
  simp only [Bounded, Fin.forall_fin_succ', push_castSucc, push_last, Fin.val_castSucc,
    Fin.val_last]

private theorem allPairs_push {n : ℕ} (R : Entry → Entry → Prop) (f : Fin n → Entry)
    (x : Entry) : AllPairs R (push f x) ↔ AllPairs R f ∧ ∀ i, R (f i) x := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simpa only [push_castSucc] using h _ _ (Fin.castSucc_lt_castSucc_iff.2 hij)
    · simpa only [push_castSucc, push_last] using h _ _ (Fin.castSucc_lt_last i)
  · rintro ⟨h, hx⟩ i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast i => simpa only [push_castSucc, push_last] using hx i
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.2 (Fin.le_last _))
      | cast i => simpa only [push_castSucc] using h _ _ (Fin.castSucc_lt_castSucc_iff.1 hij)

private theorem avoid_push {n : ℕ} (E : Finset ℕ) (f : Fin n → Entry) (x : Entry) :
    (∀ i, (push f x i).1 ∉ E) ↔ (∀ i, (f i).1 ∉ E) ∧ x.1 ∉ E := by
  simp only [Fin.forall_fin_succ', push_castSucc, push_last]

/-! ### Counting through the last entry -/

private theorem finite_bounded {n : ℕ} (P : (Fin n → Entry) → Prop)
    (h : ∀ e, P e → Bounded e) : Finite {e // P e} :=
  Finite.of_injective
    (fun e : {e // P e} => fun i =>
      ((⟨(e.1 i).1, Nat.lt_succ_of_le (h e.1 e.2 i)⟩ : Fin (i.val + 1)), (e.1 i).2))
    (by
      intro a b hab
      apply Subtype.ext
      funext i
      exact Prod.ext (congrArg (fun g => (g i).1.val) hab) (congrArg (fun g => (g i).2) hab))

private theorem finite_entry (n : ℕ) (S : Entry → Prop) (h : ∀ x, S x → x.1 ≤ n) :
    Finite {x // S x} :=
  Finite.of_injective
    (fun x : {x // S x} => ((⟨x.1.1, Nat.lt_succ_of_le (h x.1 x.2)⟩ : Fin (n + 1)), x.1.2))
    (by
      intro a b hab
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
      exact Subtype.ext (Prod.ext hab.1 hab.2))

private theorem card_zero (P : (Fin 0 → Entry) → Prop) (h : ∀ e, P e) :
    Nat.card {e // P e} = 1 :=
  Nat.card_eq_one_iff_unique.2
    ⟨⟨fun _ _ => Subtype.ext (funext fun i => i.elim0)⟩, ⟨⟨fun i => i.elim0, h _⟩⟩⟩

-- Split the words by their last entry: either it lies in `S`, or it is the single entry `c`.
private theorem card_push {n : ℕ} (P : (Fin (n + 1) → Entry) → Prop)
    (A B : (Fin n → Entry) → Prop) (S : Entry → Prop) (c : Entry) (hc : ¬ S c)
    (hA : ∀ f, A f → Bounded f) (hB : ∀ f, B f → Bounded f) (hS : ∀ x, S x → x.1 ≤ n)
    (h : ∀ f x, P (push f x) ↔ (A f ∧ S x) ∨ (B f ∧ x = c)) :
    Nat.card {e // P e} = Nat.card {f // A f} * Nat.card {x // S x} + Nat.card {f // B f} := by
  classical
  have := finite_bounded A hA
  have := finite_bounded B hB
  have := finite_entry n S hS
  have hP : ∀ e : {e // P e}, (A (pop e.1) ∧ S (e.1 (Fin.last n))) ∨
      (B (pop e.1) ∧ e.1 (Fin.last n) = c) := fun e =>
    (h _ _).1 (by rw [push_pop]; exact e.2)
  let e₁ : {e : {e // P e} // S (e.1 (Fin.last n))} ≃ {f // A f} × {x // S x} :=
    { toFun := fun e => (⟨pop e.1.1, (hP e.1).elim And.left fun h' => absurd (h'.2 ▸ e.2) hc⟩,
        ⟨e.1.1 (Fin.last n), e.2⟩)
      invFun := fun p => ⟨⟨push p.1.1 p.2.1, (h _ _).2 (Or.inl ⟨p.1.2, p.2.2⟩)⟩, by
        simpa only [push_last] using p.2.2⟩
      left_inv := fun e => Subtype.ext (Subtype.ext (push_pop _))
      right_inv := fun p => Prod.ext (Subtype.ext (pop_push _ _)) (Subtype.ext (push_last _ _)) }
  let e₂ : {e : {e // P e} // ¬ S (e.1 (Fin.last n))} ≃ {f // B f} :=
    { toFun := fun e => ⟨pop e.1.1, (hP e.1).elim (fun h' => absurd h'.2 e.2) And.left⟩
      invFun := fun f => ⟨⟨push f.1 c, (h _ _).2 (Or.inr ⟨f.2, rfl⟩)⟩, by
        simpa only [push_last] using hc⟩
      left_inv := fun e => by
        have hl : e.1.1 (Fin.last n) = c :=
          (hP e.1).elim (fun h' => absurd h'.2 e.2) And.right
        apply Subtype.ext
        apply Subtype.ext
        change push (pop e.1.1) c = e.1.1
        rw [← hl, push_pop]
      right_inv := fun f => Subtype.ext (pop_push _ _) }
  have : Finite {e : {e // P e} // S (e.1 (Fin.last n))} := Finite.of_equiv _ e₁.symm
  have : Finite {e : {e // P e} // ¬ S (e.1 (Fin.last n))} := Finite.of_equiv _ e₂.symm
  rw [← Nat.card_congr (Equiv.sumCompl fun e : {e // P e} => S (e.1 (Fin.last n))),
    Nat.card_sum, Nat.card_congr e₁, Nat.card_congr e₂, Nat.card_prod]

private theorem card_push_one {n : ℕ} (P : (Fin (n + 1) → Entry) → Prop)
    (B : (Fin n → Entry) → Prop) (c : Entry) (hB : ∀ f, B f → Bounded f)
    (h : ∀ f x, P (push f x) ↔ B f ∧ x = c) :
    Nat.card {e // P e} = Nat.card {f // B f} := by
  have : IsEmpty {f : Fin n → Entry // False} := ⟨fun f => f.2⟩
  rw [card_push P (fun _ => False) B (fun _ => False) c id (fun _ h => h.elim) hB
    (fun _ h => h.elim) (fun f x => by simpa using h f x), Nat.card_of_isEmpty, zero_mul,
    zero_add]

private theorem card_push_prod {n : ℕ} (P : (Fin (n + 1) → Entry) → Prop)
    (A : (Fin n → Entry) → Prop) (S : Entry → Prop) (c : Entry) (hc : ¬ S c)
    (hA : ∀ f, A f → Bounded f) (hS : ∀ x, S x → x.1 ≤ n)
    (h : ∀ f x, P (push f x) ↔ A f ∧ S x) :
    Nat.card {e // P e} = Nat.card {f // A f} * Nat.card {x // S x} := by
  have : IsEmpty {f : Fin n → Entry // False} := ⟨fun f => f.2⟩
  rw [card_push P A (fun _ => False) S c hc hA (fun _ h => h.elim) hS
    (fun f x => by simpa using h f x), Nat.card_of_isEmpty (α := {f : Fin n → Entry // False}),
    add_zero]

private def unbarredEquiv (T : Finset ℕ) : {x : Entry // x.2 = false ∧ x.1 ∈ T} ≃ T where
  toFun x := ⟨x.1.1, x.2.2⟩
  invFun y := ⟨(y.1, false), rfl, y.2⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.2.1.symm)
  right_inv _ := rfl

private theorem card_unbarred (T : Finset ℕ) :
    Nat.card {x : Entry // x.2 = false ∧ x.1 ∈ T} = T.card := by
  rw [Nat.card_congr (unbarredEquiv T), Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem first_lt {n : ℕ} (i : Fin n) (h : 0 < i.val) :
    (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ : Fin n) < i :=
  h

/-! ### The common count -/

/-- The common count `∑_{k ≤ n} n! / (n - k)!`. -/
private def wilfCount (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.descFactorial k

private theorem wilfCount_zero : wilfCount 0 = 1 := by
  simp [wilfCount]

private theorem wilfCount_succ (n : ℕ) : wilfCount (n + 1) = (n + 1) * wilfCount n + 1 := by
  rw [wilfCount, Finset.sum_range_succ', Nat.descFactorial_zero, wilfCount, Finset.mul_sum]
  simp only [Nat.succ_descFactorial_succ]

private theorem sum_factorial_eq (n : ℕ) :
    ∑ V ∈ (Finset.range n).powerset, (n - V.card)! = wilfCount n := by
  rw [Finset.sum_powerset_apply_card (fun k => (n - k)!), Finset.card_range, wilfCount]
  refine (Finset.sum_congr rfl fun k hk => ?_).trans
    (Finset.sum_range_reflect (fun j => n.descFactorial j) (n + 1))
  have hk : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  rw [smul_eq_mul, Nat.add_sub_cancel, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.choose_symm hk, mul_comm]

-- Words whose last entry is either an arbitrary unbarred letter or one forced barred word.
private theorem card_rec (R : Entry → Entry → Prop) (s : ∀ n, Fin n → Entry) (c : ℕ → Entry)
    (hc : ∀ n, (c n).2 = true) (hs : ∀ n, Bounded (s n))
    (h : ∀ n (f : Fin n → Entry) (x : Entry),
      (Bounded f ∧ x.1 ≤ n) ∧ (AllPairs R f ∧ ∀ i, R (f i) x) ↔
        ((Bounded f ∧ AllPairs R f) ∧ (x.2 = false ∧ x.1 ∈ Finset.range (n + 1))) ∨
          (f = s n ∧ x = c n)) (n : ℕ) :
    Nat.card (Avoiders R n) = wilfCount n := by
  induction n with
  | zero =>
    rw [card_zero _ (fun e => ⟨fun i => i.elim0, fun i => i.elim0⟩), wilfCount_zero]
  | succ n ih =>
    have hone : Nat.card {f // f = s n} = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩, ⟨⟨_, rfl⟩⟩⟩
    refine (card_push (fun e => Bounded e ∧ AllPairs R e) (fun f => Bounded f ∧ AllPairs R f)
      (· = s n) (fun x => x.2 = false ∧ x.1 ∈ Finset.range (n + 1)) (c n) (by simp [hc n])
      (fun _ h => h.1) (fun _ h => h ▸ hs n)
      (fun _ h => Nat.le_of_lt_succ (Finset.mem_range.1 h.2))
      (fun f x => by simpa only [bounded_push, allPairs_push] using h n f x)).trans ?_
    rw [ih, card_unbarred, Finset.card_range, hone, wilfCount_succ, mul_comm]

/-! ### Words sorted by their set of barred magnitudes -/

private def barVals {n : ℕ} (e : Fin n → Entry) : Finset ℕ :=
  (Finset.univ.filter fun i => (e i).2 = true).image fun i => (e i).1

private theorem mem_barVals {n : ℕ} {e : Fin n → Entry} {v : ℕ} :
    v ∈ barVals e ↔ ∃ i, (e i).2 = true ∧ (e i).1 = v := by
  simp [barVals]

private theorem barVals_push_false {n : ℕ} (f : Fin n → Entry) (v : ℕ) :
    barVals (push f (v, false)) = barVals f := by
  ext u
  simp [mem_barVals, Fin.exists_fin_succ']

private theorem barVals_push_true {n : ℕ} (f : Fin n → Entry) (v : ℕ) :
    barVals (push f (v, true)) = insert v (barVals f) := by
  ext u
  simp only [mem_barVals, Fin.exists_fin_succ', push_castSucc, push_last, Finset.mem_insert]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact Or.inr h
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr ⟨trivial, h.symm⟩
    · exact Or.inl h

private theorem barVals_lt {n : ℕ} {f : Fin n → Entry} (hf : Bounded f) {v : ℕ}
    (hv : v ∈ barVals f) : v < n := by
  obtain ⟨i, -, rfl⟩ := mem_barVals.1 hv
  exact Nat.lt_of_le_of_lt (hf i) i.isLt

private theorem barVals_zero (e : Fin 0 → Entry) : barVals e = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hv => by
    obtain ⟨i, -⟩ := mem_barVals.1 hv
    exact i.elim0

/-- Words avoiding `R` whose barred magnitudes form `V` and which use no magnitude in `E`. -/
private abbrev QSet (R : Entry → Entry → Prop) (n : ℕ) (V E : Finset ℕ) :=
  {e : Fin n → Entry // Bounded e ∧ AllPairs R e ∧ barVals e = V ∧ ∀ i, (e i).1 ∉ E}

private theorem card_eq_sum (R : Entry → Entry → Prop) (n : ℕ) :
    Nat.card (Avoiders R n) = ∑ V ∈ (Finset.range n).powerset, Nat.card (QSet R n V ∅) := by
  classical
  let φ : Avoiders R n → (Finset.range n).powerset := fun e =>
    ⟨barVals e.1, Finset.mem_powerset.2 fun _ hv => Finset.mem_range.2 (barVals_lt e.2.1 hv)⟩
  let ψ : ∀ V : (Finset.range n).powerset, {e // φ e = V} ≃ QSet R n V.1 ∅ := fun V =>
    { toFun := fun e => ⟨e.1.1, e.1.2.1, e.1.2.2, congrArg Subtype.val e.2,
        fun _ => Finset.notMem_empty _⟩
      invFun := fun q => ⟨⟨q.1, q.2.1, q.2.2.1⟩, Subtype.ext q.2.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : ∀ V : Finset ℕ, Finite (QSet R n V ∅) := fun V => finite_bounded _ fun _ h => h.1
  have : ∀ V, Finite {e // φ e = V} := fun V => Finite.of_equiv _ (ψ V).symm
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv φ), Nat.card_sigma,
    ← Finset.sum_coe_sort (Finset.range n).powerset]
  exact Fintype.sum_congr _ _ fun V => Nat.card_congr (ψ V)

private theorem card_qset_zero (R : Entry → Entry → Prop) (E : Finset ℕ) :
    Nat.card (QSet R 0 ∅ E) = 1 :=
  card_zero _ fun e => ⟨fun i => i.elim0, fun i => i.elim0, barVals_zero e, fun i => i.elim0⟩

-- With no bars, every unbarred letter may be appended.
private theorem card_qset_empty (R : Entry → Entry → Prop) (hR : ∀ a v, R (a, false) (v, false))
    (n : ℕ) (E : Finset ℕ) :
    Nat.card (QSet R (n + 1) ∅ E) =
      Nat.card (QSet R n ∅ E) *
        ((Finset.range (n + 1)).filter fun y => y ∉ (∅ : Finset ℕ) ∧ y ∉ E).card := by
  rw [← card_unbarred]
  refine card_push_prod _ _ _ (0, true) (by simp) (fun _ h => h.1)
    (fun _ h => by simpa using (Finset.mem_filter.1 h.2).1) (fun f x => ?_)
  simp only [bounded_push, allPairs_push, avoid_push]
  constructor
  · obtain ⟨v, b⟩ := x
    rintro ⟨⟨hf, hv⟩, ⟨hp, -⟩, hbar, havoid, hvE⟩
    cases b
    · rw [barVals_push_false] at hbar
      exact ⟨⟨hf, hp, hbar, havoid⟩, rfl, by simpa [Nat.lt_succ_iff] using ⟨hv, hvE⟩⟩
    · rw [barVals_push_true] at hbar
      exact absurd hbar (Finset.insert_ne_empty _ _)
  · obtain ⟨v, b⟩ := x
    rintro ⟨⟨hf, hp, hbar, havoid⟩, hb, hv⟩
    simp only at hb
    subst hb
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, not_false_eq_true,
      true_and] at hv
    refine ⟨⟨hf, Nat.le_of_lt_succ hv.1⟩, ⟨hp, fun i => ?_⟩, by rw [barVals_push_false, hbar],
      havoid, hv.2⟩
    have hi : (f i).2 = false := by
      cases h : (f i).2
      · rfl
      · exact absurd (mem_barVals.2 ⟨i, h, rfl⟩) (by rw [hbar]; exact Finset.notMem_empty _)
    have : f i = ((f i).1, false) := Prod.ext rfl hi
    rw [this]
    exact hR _ _

/-! ### The product formula for the class with a strict record after each bar -/

private def gcount (V E : Finset ℕ) (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter fun y => y ∉ V ∧ y ∉ E).card

private def prodCount (n : ℕ) (V E : Finset ℕ) : ℕ :=
  ∏ x ∈ (Finset.range n).filter (· ∉ V), gcount V E x

private theorem prodCount_mem {n : ℕ} {V : Finset ℕ} (E : Finset ℕ) (hn : n ∈ V) :
    prodCount (n + 1) V E = prodCount n (V.erase n) E := by
  have hs : (Finset.range (n + 1)).filter (· ∉ V) = (Finset.range n).filter (· ∉ V.erase n) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, not_and]
    constructor
    · rintro ⟨hy, hyV⟩
      have : y ≠ n := fun h => hyV (h ▸ hn)
      exact ⟨by omega, fun _ => hyV⟩
    · rintro ⟨hy, hyV⟩
      exact ⟨by omega, hyV (by omega)⟩
  rw [prodCount, prodCount, hs]
  refine Finset.prod_congr rfl fun x hx => ?_
  have hx : x < n := Finset.mem_range.1 (Finset.mem_filter.1 hx).1
  unfold gcount
  congr 1
  refine Finset.filter_congr fun y hy => ?_
  have : y ≠ n := by have := Finset.mem_range.1 hy; omega
  simp [Finset.mem_erase, this]

private theorem prodCount_not {n : ℕ} {V : Finset ℕ} (E : Finset ℕ) (hn : n ∉ V) :
    prodCount (n + 1) V E = prodCount n V E * gcount V E n := by
  rw [prodCount, prodCount, Finset.range_add_one, Finset.filter_insert, ite_eq_left hn,
    Finset.prod_insert (by simp), mul_comm]

private theorem prodCount_erase {n w : ℕ} {V : Finset ℕ} (E : Finset ℕ) (hw : w ∈ V)
    (hwn : w < n) :
    prodCount n (V.erase w) (insert w E) = gcount V E w * prodCount n V E := by
  have hs : (Finset.range n).filter (· ∉ V.erase w) =
      insert w ((Finset.range n).filter (· ∉ V)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Finset.mem_insert, not_and]
    constructor
    · rintro ⟨hy, hyV⟩
      by_cases h : y = w
      · exact Or.inl h
      · exact Or.inr ⟨hy, hyV h⟩
    · rintro (rfl | ⟨hy, hyV⟩)
      · exact ⟨hwn, fun h => absurd rfl h⟩
      · exact ⟨hy, fun _ => hyV⟩
  have hg : ∀ x, gcount (V.erase w) (insert w E) x = gcount V E x := fun x => by
    unfold gcount
    congr 1
    refine Finset.filter_congr fun y _ => ?_
    by_cases h : y = w
    · subst h
      simp [hw]
    · simp [Finset.mem_erase, h]
  rw [prodCount, hs, Finset.prod_insert (by simp [hw]), hg]
  simp only [hg]
  rfl

private theorem gcount_split {n w : ℕ} {V : Finset ℕ} (E : Finset ℕ) (hmax : ∀ v ∈ V, v ≤ w)
    (hwn : w ≤ n) :
    ((Finset.range (n + 1)).filter fun y => w < y ∧ y ∉ E).card + gcount V E w =
      gcount V E n := by
  classical
  unfold gcount
  rw [← Finset.card_filter_add_card_filter_not
    (s := (Finset.range (n + 1)).filter fun y => y ∉ V ∧ y ∉ E) (fun y => w < y)]
  congr 2
  · ext y
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hy, hwy, hyE⟩
      exact ⟨⟨hy, fun hyV => absurd (hmax y hyV) (by omega), hyE⟩, hwy⟩
    · rintro ⟨⟨hy, -, hyE⟩, hwy⟩
      exact ⟨hy, hwy, hyE⟩
  · ext y
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hy, hyV, hyE⟩
      exact ⟨⟨by omega, hyV, hyE⟩, by omega⟩
    · rintro ⟨⟨-, hyV, hyE⟩, hwy⟩
      exact ⟨by omega, hyV, hyE⟩

private theorem prodCount_empty : ∀ (n : ℕ) (V : Finset ℕ), V ⊆ Finset.range n →
    prodCount n V ∅ = (n - V.card)!
  | 0, V, hV => by
    have : V = ∅ := Finset.subset_empty.1 (by simpa using hV)
    subst this
    simp [prodCount]
  | n + 1, V, hV => by
    by_cases hn : n ∈ V
    · have hsub : V.erase n ⊆ Finset.range n := fun y hy => by
        obtain ⟨hyn, hyV⟩ := Finset.mem_erase.1 hy
        have := Finset.mem_range.1 (hV hyV)
        exact Finset.mem_range.2 (by omega)
      rw [prodCount_mem _ hn, prodCount_empty n _ hsub, Finset.card_erase_of_mem hn]
      have := Finset.card_pos.2 ⟨n, hn⟩
      congr 1
      omega
    · have hsub : V ⊆ Finset.range n := fun y hy => by
        have := Finset.mem_range.1 (hV hy)
        have : y ≠ n := fun h => hn (h ▸ hy)
        exact Finset.mem_range.2 (by omega)
      have hcard : V.card ≤ n := by simpa using Finset.card_le_card hsub
      have hg : gcount V ∅ n = n + 1 - V.card := by
        unfold gcount
        have : ((Finset.range (n + 1)).filter fun y => y ∉ V ∧ y ∉ (∅ : Finset ℕ)) =
            Finset.range (n + 1) \ V := by
          ext y
          simp
        rw [this, Finset.card_sdiff_of_subset (hsub.trans fun y hy =>
          Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hy))), Finset.card_range]
      rw [prodCount_not _ hn, prodCount_empty n V hsub, hg,
        show n + 1 - V.card = (n - V.card) + 1 by omega, Nat.factorial_succ, mul_comm]

/-! ### The class `{1̄0̄, 1̄0, 0̄0̄, 0̄0, 00̄}` -/

private def R3 (x y : Entry) : Prop :=
  (x.2 = true → x.1 < y.1) ∧ (x.2 = false → y.2 = true → x.1 ≠ y.1)

private theorem pair3 (x y : Entry) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ ({⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.eq, true, true⟩,
      ⟨.eq, true, false⟩, ⟨.eq, false, true⟩} : Finset SignedPattern2) ↔ R3 x y := by
  obtain ⟨a, s⟩ := x
  obtain ⟨b, t⟩ := y
  cases s <;> cases t <;>
    simp [R3, SignedPattern2.mk.injEq, compare_gt_iff_gt] <;> omega

private theorem q3_mem {n : ℕ} {V E : Finset ℕ} (hn : n ∈ V) (hVE : Disjoint V E) :
    Nat.card (QSet R3 (n + 1) V E) = Nat.card (QSet R3 n (V.erase n) E) := by
  refine card_push_one _ _ (n, true) (fun _ h => h.1) (fun f x => ?_)
  simp only [bounded_push, allPairs_push, avoid_push]
  constructor
  · obtain ⟨v, b⟩ := x
    rintro ⟨⟨hf, -⟩, ⟨hp, -⟩, hbar, havoid, -⟩
    have hnb : n ∉ barVals f := fun h => lt_irrefl n (barVals_lt hf h)
    cases b
    · rw [barVals_push_false] at hbar
      exact absurd (hbar ▸ hn : n ∈ barVals f) hnb
    · rw [barVals_push_true] at hbar
      have hvn : n = v := by
        have h' : n ∈ insert v (barVals f) := hbar ▸ hn
        exact (Finset.mem_insert.1 h').resolve_right hnb
      subst hvn
      exact ⟨⟨hf, hp, by rw [← hbar, Finset.erase_insert hnb], havoid⟩, rfl⟩
  · rintro ⟨⟨hf, hp, hbar, havoid⟩, rfl⟩
    refine ⟨⟨hf, le_rfl⟩, ⟨hp, fun i => ⟨fun _ => ?_, fun _ _ => ?_⟩⟩, ?_, havoid,
      Finset.disjoint_left.1 hVE hn⟩
    · have := hf i
      have := i.isLt
      change (f i).1 < n
      omega
    · have := hf i
      have := i.isLt
      change (f i).1 ≠ n
      omega
    · rw [barVals_push_true, hbar, Finset.insert_erase hn]

private theorem q3_max {n : ℕ} {V E : Finset ℕ} (hne : V.Nonempty)
    (hV : V ⊆ Finset.range (n + 1)) (hVE : Disjoint V E) :
    Nat.card (QSet R3 (n + 1) V E) =
      Nat.card (QSet R3 n V E) *
          ((Finset.range (n + 1)).filter fun y => V.max' hne < y ∧ y ∉ E).card +
        Nat.card (QSet R3 n (V.erase (V.max' hne)) (insert (V.max' hne) E)) := by
  set w := V.max' hne with hwdef
  have hwV : w ∈ V := Finset.max'_mem V hne
  have hmax : ∀ v ∈ V, v ≤ w := fun v hv => Finset.le_max' V v hv
  have hwn : w ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 (hV hwV))
  rw [← card_unbarred]
  refine card_push _ _ _ _ (w, true) (by simp) (fun _ h => h.1) (fun _ h => h.1)
    (fun _ h => Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 h.2).1))
    (fun f x => ?_)
  simp only [bounded_push, allPairs_push, avoid_push]
  constructor
  · obtain ⟨v, b⟩ := x
    rintro ⟨⟨hf, hv⟩, ⟨hp, hR⟩, hbar, havoid, hvE⟩
    cases b
    · rw [barVals_push_false] at hbar
      left
      obtain ⟨i, hi, hiw⟩ := mem_barVals.1 (hbar ▸ hwV : w ∈ barVals f)
      have hwv : w < v := hiw ▸ (hR i).1 hi
      exact ⟨⟨hf, hp, hbar, havoid⟩, rfl,
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hv), hwv, hvE⟩⟩
    · rw [barVals_push_true] at hbar
      right
      have hvw : v ≤ w := hmax v (hbar ▸ Finset.mem_insert_self v _)
      have hwb : w ∉ barVals f := fun h => by
        obtain ⟨i, hi, hiw⟩ := mem_barVals.1 h
        have := (hR i).1 hi
        simp only at this
        omega
      have hwv : w = v := by
        have h' : w ∈ insert v (barVals f) := hbar ▸ hwV
        exact (Finset.mem_insert.1 h').resolve_right hwb
      subst hwv
      refine ⟨⟨hf, hp, by rw [← hbar, Finset.erase_insert hwb], fun i => ?_⟩, rfl⟩
      rw [Finset.mem_insert, not_or]
      refine ⟨fun hiw => ?_, havoid i⟩
      cases hi : (f i).2
      · exact (hR i).2 hi rfl hiw
      · exact hwb (mem_barVals.2 ⟨i, hi, hiw⟩)
  · rintro (⟨⟨hf, hp, hbar, havoid⟩, hb, hv⟩ | ⟨⟨hf, hp, hbar, havoid⟩, rfl⟩)
    · obtain ⟨v, b⟩ := x
      simp only at hb
      subst hb
      obtain ⟨hvn, hwv, hvE⟩ := Finset.mem_filter.1 hv
      refine ⟨⟨hf, Nat.le_of_lt_succ (Finset.mem_range.1 hvn)⟩, ⟨hp, fun i => ⟨fun hi => ?_,
        fun _ h => absurd h (by simp)⟩⟩, by rw [barVals_push_false, hbar], havoid, hvE⟩
      have := hmax _ (hbar ▸ mem_barVals.2 ⟨i, hi, rfl⟩)
      change (f i).1 < v
      omega
    · refine ⟨⟨hf, hwn⟩, ⟨hp, fun i => ⟨fun hi => ?_, fun _ _ => ?_⟩⟩, ?_, fun i => ?_,
        Finset.disjoint_left.1 hVE hwV⟩
      · have hm : (f i).1 ∈ V.erase w := hbar ▸ mem_barVals.2 ⟨i, hi, rfl⟩
        obtain ⟨hne', hmV⟩ := Finset.mem_erase.1 hm
        have := hmax _ hmV
        change (f i).1 < w
        omega
      · exact fun h => havoid i (h ▸ Finset.mem_insert_self _ _)
      · rw [barVals_push_true, hbar, Finset.insert_erase hwV]
      · exact fun h => havoid i (Finset.mem_insert_of_mem h)

private theorem q3_card : ∀ (n : ℕ) (V E : Finset ℕ), V ⊆ Finset.range n → Disjoint V E →
    Nat.card (QSet R3 n V E) = prodCount n V E
  | 0, V, E, hV, _ => by
    have : V = ∅ := Finset.subset_empty.1 (by simpa using hV)
    subst this
    rw [card_qset_zero]
    rfl
  | n + 1, V, E, hV, hVE => by
    by_cases hn : n ∈ V
    · have hsub : V.erase n ⊆ Finset.range n := fun y hy => by
        obtain ⟨hyn, hyV⟩ := Finset.mem_erase.1 hy
        have := Finset.mem_range.1 (hV hyV)
        exact Finset.mem_range.2 (by omega)
      rw [q3_mem hn hVE, q3_card n _ _ hsub (Finset.disjoint_of_subset_left
        (Finset.erase_subset _ _) hVE), prodCount_mem _ hn]
    · have hsub : V ⊆ Finset.range n := fun y hy => by
        have := Finset.mem_range.1 (hV hy)
        have : y ≠ n := fun h => hn (h ▸ hy)
        exact Finset.mem_range.2 (by omega)
      rcases V.eq_empty_or_nonempty with rfl | hne
      · rw [card_qset_empty R3 (fun _ _ => ⟨fun h => absurd h (by simp), fun _ h => absurd h
          (by simp)⟩), q3_card n ∅ E hsub hVE, prodCount_not _ hn]
        rfl
      · set w := V.max' hne with hwdef
        have hwV : w ∈ V := Finset.max'_mem V hne
        have hmax : ∀ v ∈ V, v ≤ w := fun v hv => Finset.le_max' V v hv
        have hwn : w < n := Finset.mem_range.1 (hsub hwV)
        have hsub' : V.erase w ⊆ Finset.range n := (Finset.erase_subset _ _).trans hsub
        have hdis : Disjoint (V.erase w) (insert w E) := by
          rw [Finset.disjoint_left]
          intro y hy hy'
          obtain ⟨hyw, hyV⟩ := Finset.mem_erase.1 hy
          rcases Finset.mem_insert.1 hy' with h | h
          · exact hyw h
          · exact Finset.disjoint_left.1 hVE hyV h
        rw [q3_max hne hV hVE, ← hwdef, q3_card n V E hsub hVE, q3_card n _ _ hsub' hdis,
          prodCount_erase _ hwV hwn, prodCount_not _ hn, ← gcount_split E hmax hwn.le]
        ring

/-! ### The class `{1̄0̄, 1̄0, 0̄0̄, 0̄0, 0̄1}` -/

private def R7 (x y : Entry) : Prop :=
  x.2 = true → y.2 = true ∧ x.1 < y.1

private theorem pair7 (x y : Entry) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ ({⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.eq, true, true⟩,
      ⟨.eq, true, false⟩, ⟨.lt, true, false⟩} : Finset SignedPattern2) ↔ R7 x y := by
  obtain ⟨a, s⟩ := x
  obtain ⟨b, t⟩ := y
  cases s <;> cases t <;>
    simp [R7, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt] <;> omega

private theorem q7_max {n : ℕ} {V : Finset ℕ} (hne : V.Nonempty)
    (hV : V ⊆ Finset.range (n + 1)) :
    Nat.card (QSet R7 (n + 1) V ∅) = Nat.card (QSet R7 n (V.erase (V.max' hne)) ∅) := by
  set w := V.max' hne with hwdef
  have hwV : w ∈ V := Finset.max'_mem V hne
  have hmax : ∀ v ∈ V, v ≤ w := fun v hv => Finset.le_max' V v hv
  have hwn : w ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 (hV hwV))
  refine card_push_one _ _ (w, true) (fun _ h => h.1) (fun f x => ?_)
  simp only [bounded_push, allPairs_push, avoid_push]
  constructor
  · obtain ⟨v, b⟩ := x
    rintro ⟨⟨hf, -⟩, ⟨hp, hR⟩, hbar, havoid, -⟩
    cases b
    · rw [barVals_push_false] at hbar
      obtain ⟨i, hi, -⟩ := mem_barVals.1 (hbar ▸ hwV : w ∈ barVals f)
      exact absurd ((hR i) hi).1 (by simp)
    · rw [barVals_push_true] at hbar
      have hvw : v ≤ w := hmax v (hbar ▸ Finset.mem_insert_self v _)
      have hwb : w ∉ barVals f := fun h => by
        obtain ⟨i, hi, hiw⟩ := mem_barVals.1 h
        have := ((hR i) hi).2
        simp only at this
        omega
      have hwv : w = v := by
        have h' : w ∈ insert v (barVals f) := hbar ▸ hwV
        exact (Finset.mem_insert.1 h').resolve_right hwb
      subst hwv
      exact ⟨⟨hf, hp, by rw [← hbar, Finset.erase_insert hwb], havoid⟩, rfl⟩
  · rintro ⟨⟨hf, hp, hbar, havoid⟩, rfl⟩
    refine ⟨⟨hf, hwn⟩, ⟨hp, fun i hi => ⟨rfl, ?_⟩⟩, ?_, havoid, Finset.notMem_empty _⟩
    · have hm : (f i).1 ∈ V.erase w := hbar ▸ mem_barVals.2 ⟨i, hi, rfl⟩
      obtain ⟨hne', hmV⟩ := Finset.mem_erase.1 hm
      have := hmax _ hmV
      change (f i).1 < w
      omega
    · rw [barVals_push_true, hbar, Finset.insert_erase hwV]

private theorem q7_card : ∀ (n : ℕ) (V : Finset ℕ), V ⊆ Finset.range n →
    Nat.card (QSet R7 n V ∅) = (n - V.card)!
  | 0, V, hV => by
    have : V = ∅ := Finset.subset_empty.1 (by simpa using hV)
    subst this
    rw [card_qset_zero]
    rfl
  | n + 1, V, hV => by
    rcases V.eq_empty_or_nonempty with rfl | hne
    · rw [card_qset_empty R7 (fun _ _ h => absurd h (by simp)), q7_card n ∅ (by simp)]
      have : ((Finset.range (n + 1)).filter fun y => y ∉ (∅ : Finset ℕ) ∧ y ∉ (∅ : Finset ℕ)) =
          Finset.range (n + 1) := by
        ext y
        simp
      rw [this, Finset.card_range, Finset.card_empty, Nat.sub_zero, Nat.sub_zero,
        Nat.factorial_succ, mul_comm]
    · have hwV : V.max' hne ∈ V := Finset.max'_mem V hne
      have hsub : V.erase (V.max' hne) ⊆ Finset.range n := fun y hy => by
        obtain ⟨hyw, hyV⟩ := Finset.mem_erase.1 hy
        have h1 := Finset.le_max' V y hyV
        have h2 := Finset.mem_range.1 (hV hwV)
        exact Finset.mem_range.2 (by omega)
      have hcard : V.card ≤ n + 1 := by simpa using Finset.card_le_card hV
      have hpos := Finset.card_pos.2 hne
      rw [q7_max hne hV, q7_card n _ hsub, Finset.card_erase_of_mem hwV]
      congr 1
      omega

/-! ### The classes counted by appending a last letter -/

private theorem barred_zero {R : Entry → Entry → Prop} {n : ℕ} {f : Fin n → Entry}
    (hf : Bounded f) (hp : AllPairs R f)
    (hR : ∀ x y : Entry, x.1 = 0 → y.2 = true → R x y → y.1 = 0) (i : Fin n)
    (hi : (f i).2 = true) : (f i).1 = 0 := by
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · have := hf i
    omega
  · have hz := hf ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
    exact hR _ _ (Nat.le_zero.1 hz) hi (hp _ _ (first_lt i hpos))

-- The first entry of a word of positive length has magnitude zero.
private theorem first_zero {n : ℕ} {f : Fin n → Entry} (hf : Bounded f) (h : 0 < n) :
    (f ⟨0, h⟩).1 = 0 :=
  Nat.le_zero.1 (hf _)

private def R1 (x y : Entry) : Prop :=
  (x.2 = false → y.2 = false) ∧ (x.2 = true → y.2 = false → x.1 ≤ y.1) ∧
    (x.2 = true → y.2 = true → y.1 ≤ x.1)

private theorem pair1 (x y : Entry) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ ({⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩,
      ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} : Finset SignedPattern2) ↔ R1 x y := by
  obtain ⟨a, s⟩ := x
  obtain ⟨b, t⟩ := y
  cases s <;> cases t <;>
    simp [R1, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt]
  omega

private theorem zero1 : ∀ x y : Entry, x.1 = 0 → y.2 = true → R1 x y → y.1 = 0 := by
  rintro ⟨a, s⟩ ⟨b, t⟩ ha ht ⟨h1, -, h3⟩
  simp only at ha ht ⊢
  subst ht
  cases s
  · exact absurd (h1 rfl) (by simp)
  · have := h3 rfl rfl
    simp only at this
    omega

private theorem step1 (n : ℕ) (f : Fin n → Entry) (x : Entry) :
    (Bounded f ∧ x.1 ≤ n) ∧ (AllPairs R1 f ∧ ∀ i, R1 (f i) x) ↔
      ((Bounded f ∧ AllPairs R1 f) ∧ (x.2 = false ∧ x.1 ∈ Finset.range (n + 1))) ∨
        (f = (fun _ => (0, true)) ∧ x = (0, true)) := by
  constructor
  · obtain ⟨v, b⟩ := x
    rintro ⟨⟨hf, hv⟩, hp, hR⟩
    cases b
    · exact Or.inl ⟨⟨hf, hp⟩, rfl, Finset.mem_range.2 (Nat.lt_succ_of_le hv)⟩
    · right
      have hbar : ∀ i, (f i).2 = true := fun i => by
        cases h : (f i).2
        · exact absurd ((hR i).1 h) (by simp)
        · rfl
      refine ⟨funext fun i => Prod.ext (barred_zero hf hp zero1 i (hbar i)) (hbar i), ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only at hv
        simp [Nat.le_zero.1 hv]
      · have h1 := (hR ⟨0, hn⟩).2.2 (hbar _) rfl
        have h2 := first_zero hf hn
        simp only at h1
        simp only [Prod.mk.injEq, and_true]
        omega
  · rintro (⟨⟨hf, hp⟩, hb, hv⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨v, b⟩ := x
      simp only at hb
      subst hb
      refine ⟨⟨hf, Nat.le_of_lt_succ (Finset.mem_range.1 hv)⟩, hp, fun i =>
        ⟨fun _ => rfl, fun hi _ => ?_, fun _ h => absurd h (by simp)⟩⟩
      rw [barred_zero hf hp zero1 i hi]
      exact Nat.zero_le _
    · exact ⟨⟨fun _ => Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ => by simp [R1],
        fun _ => by simp [R1]⟩

private def R2 (x y : Entry) : Prop :=
  (x.2 = false → y.2 = false) ∧ (x.2 = true → y.2 = true → x.1 = y.1)

private theorem pair2 (x y : Entry) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ ({⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩,
      ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} : Finset SignedPattern2) ↔ R2 x y := by
  obtain ⟨a, s⟩ := x
  obtain ⟨b, t⟩ := y
  cases s <;> cases t <;>
    simp [R2, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt] <;> omega

private theorem step2 (n : ℕ) (f : Fin n → Entry) (x : Entry) :
    (Bounded f ∧ x.1 ≤ n) ∧ (AllPairs R2 f ∧ ∀ i, R2 (f i) x) ↔
      ((Bounded f ∧ AllPairs R2 f) ∧ (x.2 = false ∧ x.1 ∈ Finset.range (n + 1))) ∨
        (f = (fun _ => (0, true)) ∧ x = (0, true)) := by
  constructor
  · obtain ⟨v, b⟩ := x
    rintro ⟨⟨hf, hv⟩, hp, hR⟩
    cases b
    · exact Or.inl ⟨⟨hf, hp⟩, rfl, Finset.mem_range.2 (Nat.lt_succ_of_le hv)⟩
    · right
      have hbar : ∀ i, (f i).2 = true := fun i => by
        cases h : (f i).2
        · exact absurd ((hR i).1 h) (by simp)
        · rfl
      have hval : ∀ i, (f i).1 = v := fun i => (hR i).2 (hbar i) rfl
      have hv0 : v = 0 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simpa using hv
        · rw [← hval ⟨0, hn⟩]
          exact first_zero hf hn
      subst hv0
      exact ⟨funext fun i => Prod.ext (hval i) (hbar i), rfl⟩
  · rintro (⟨⟨hf, hp⟩, hb, hv⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨v, b⟩ := x
      simp only at hb
      subst hb
      exact ⟨⟨hf, Nat.le_of_lt_succ (Finset.mem_range.1 hv)⟩, hp, fun _ =>
        ⟨fun _ => rfl, fun _ h => absurd h (by simp)⟩⟩
    · exact ⟨⟨fun _ => Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ => by simp [R2],
        fun _ => by simp [R2]⟩

private def R4 (x y : Entry) : Prop :=
  (x.2 = false → y.2 = false) ∧ (x.2 = true → y.2 = true → x.1 < y.1)

private theorem pair4 (x y : Entry) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ ({⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
      ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} : Finset SignedPattern2) ↔ R4 x y := by
  obtain ⟨a, s⟩ := x
  obtain ⟨b, t⟩ := y
  cases s <;> cases t <;>
    simp [R4, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt] <;> omega

private theorem step4 (n : ℕ) (f : Fin n → Entry) (x : Entry) :
    (Bounded f ∧ x.1 ≤ n) ∧ (AllPairs R4 f ∧ ∀ i, R4 (f i) x) ↔
      ((Bounded f ∧ AllPairs R4 f) ∧ (x.2 = false ∧ x.1 ∈ Finset.range (n + 1))) ∨
        (f = (fun i => (i.val, true)) ∧ x = (n, true)) := by
  constructor
  · obtain ⟨v, b⟩ := x
    rintro ⟨⟨hf, hv⟩, hp, hR⟩
    cases b
    · exact Or.inl ⟨⟨hf, hp⟩, rfl, Finset.mem_range.2 (Nat.lt_succ_of_le hv)⟩
    · right
      have hbar : ∀ i, (f i).2 = true := fun i => by
        cases h : (f i).2
        · exact absurd ((hR i).1 h) (by simp)
        · rfl
      -- Barred magnitudes increase strictly from the start.
      have hge : ∀ k (hk : k < n), k ≤ (f ⟨k, hk⟩).1 := by
        intro k
        induction k with
        | zero => exact fun _ => Nat.zero_le _
        | succ k ih =>
          intro hk
          have := (hp ⟨k, by omega⟩ ⟨k + 1, hk⟩ (show k < k + 1 by omega)).2 (hbar _) (hbar _)
          have := ih (by omega)
          omega
      refine ⟨funext fun i => Prod.ext (le_antisymm (hf i) (hge i.val i.isLt)) (hbar i), ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only at hv
        simp [Nat.le_zero.1 hv]
      · have h1 := (hR ⟨n - 1, by omega⟩).2 (hbar _) rfl
        have h2 := hge (n - 1) (by omega)
        simp only at h1
        simp only [Prod.mk.injEq, and_true]
        omega
  · rintro (⟨⟨hf, hp⟩, hb, hv⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨v, b⟩ := x
      simp only at hb
      subst hb
      exact ⟨⟨hf, Nat.le_of_lt_succ (Finset.mem_range.1 hv)⟩, hp, fun _ =>
        ⟨fun _ => rfl, fun _ h => absurd h (by simp)⟩⟩
    · refine ⟨⟨fun _ => le_rfl, le_rfl⟩, fun i j hij => ⟨by simp, fun _ _ => hij⟩,
        fun i => ⟨by simp, fun _ _ => i.isLt⟩⟩

private def R5 (x y : Entry) : Prop :=
  y.2 = true → x.2 = false ∧ x.1 = y.1

private theorem pair5 (x y : Entry) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ ({⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
      ⟨.lt, false, true⟩, ⟨.gt, false, true⟩} : Finset SignedPattern2) ↔ R5 x y := by
  obtain ⟨a, s⟩ := x
  obtain ⟨b, t⟩ := y
  cases s <;> cases t <;>
    simp [R5, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt]
  omega

private theorem step5 (n : ℕ) (f : Fin n → Entry) (x : Entry) :
    (Bounded f ∧ x.1 ≤ n) ∧ (AllPairs R5 f ∧ ∀ i, R5 (f i) x) ↔
      ((Bounded f ∧ AllPairs R5 f) ∧ (x.2 = false ∧ x.1 ∈ Finset.range (n + 1))) ∨
        (f = (fun _ => (0, false)) ∧ x = (0, true)) := by
  constructor
  · obtain ⟨v, b⟩ := x
    rintro ⟨⟨hf, hv⟩, hp, hR⟩
    cases b
    · exact Or.inl ⟨⟨hf, hp⟩, rfl, Finset.mem_range.2 (Nat.lt_succ_of_le hv)⟩
    · right
      have hv0 : v = 0 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simpa using hv
        · have h1 := ((hR ⟨0, hn⟩) rfl).2
          have h2 := first_zero hf hn
          simp only at h1
          omega
      subst hv0
      exact ⟨funext fun i => Prod.ext ((hR i) rfl).2 ((hR i) rfl).1, rfl⟩
  · rintro (⟨⟨hf, hp⟩, hb, hv⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨v, b⟩ := x
      simp only at hb
      subst hb
      exact ⟨⟨hf, Nat.le_of_lt_succ (Finset.mem_range.1 hv)⟩, hp, fun _ h => absurd h (by simp)⟩
    · exact ⟨⟨fun _ => Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ => by simp [R5],
        fun _ => by simp [R5]⟩

private def R6 (x y : Entry) : Prop :=
  (x.2 = true → y.2 = false → x.1 ≤ y.1) ∧ (x.2 = true → y.2 = true → y.1 < x.1) ∧
    (x.2 = false → y.2 = true → x.1 = y.1)

private theorem pair6 (x y : Entry) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ ({⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
      ⟨.lt, false, true⟩, ⟨.gt, false, true⟩} : Finset SignedPattern2) ↔ R6 x y := by
  obtain ⟨a, s⟩ := x
  obtain ⟨b, t⟩ := y
  cases s <;> cases t <;>
    simp [R6, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt]
  omega

private theorem zero6 : ∀ x y : Entry, x.1 = 0 → y.2 = true → R6 x y → y.1 = 0 := by
  rintro ⟨a, s⟩ ⟨b, t⟩ ha ht ⟨-, h2, h3⟩
  simp only at ha ht ⊢
  subst ht
  cases s
  · have := h3 rfl rfl
    simp only at this
    omega
  · have := h2 rfl rfl
    simp only at this
    omega

private theorem step6 (n : ℕ) (f : Fin n → Entry) (x : Entry) :
    (Bounded f ∧ x.1 ≤ n) ∧ (AllPairs R6 f ∧ ∀ i, R6 (f i) x) ↔
      ((Bounded f ∧ AllPairs R6 f) ∧ (x.2 = false ∧ x.1 ∈ Finset.range (n + 1))) ∨
        (f = (fun _ => (0, false)) ∧ x = (0, true)) := by
  constructor
  · obtain ⟨v, b⟩ := x
    rintro ⟨⟨hf, hv⟩, hp, hR⟩
    cases b
    · exact Or.inl ⟨⟨hf, hp⟩, rfl, Finset.mem_range.2 (Nat.lt_succ_of_le hv)⟩
    · right
      have hunbar : ∀ i, (f i).2 = false := fun i => by
        cases h : (f i).2
        · rfl
        · have := (hR i).2.1 h rfl
          rw [barred_zero hf hp zero6 i h] at this
          exact absurd this (Nat.not_lt_zero _)
      have hval : ∀ i, (f i).1 = v := fun i => (hR i).2.2 (hunbar i) rfl
      have hv0 : v = 0 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simpa using hv
        · rw [← hval ⟨0, hn⟩]
          exact first_zero hf hn
      subst hv0
      exact ⟨funext fun i => Prod.ext (hval i) (hunbar i), rfl⟩
  · rintro (⟨⟨hf, hp⟩, hb, hv⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨v, b⟩ := x
      simp only at hb
      subst hb
      refine ⟨⟨hf, Nat.le_of_lt_succ (Finset.mem_range.1 hv)⟩, hp, fun i =>
        ⟨fun hi _ => ?_, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩⟩
      rw [barred_zero hf hp zero6 i hi]
      exact Nat.zero_le _
    · exact ⟨⟨fun _ => Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ => by simp [R6],
        fun _ => by simp [R6]⟩

/-! ### The seven counts -/

private theorem count1 :
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩,
      ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} = wilfCount :=
  funext fun n => (count_eq_card _ R1 pair1 n).trans
    (card_rec R1 (fun _ _ => (0, true)) (fun _ => (0, true)) (fun _ => rfl)
      (fun _ _ => Nat.zero_le _) step1 n)

private theorem count2 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩,
      ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} = wilfCount :=
  funext fun n => (count_eq_card _ R2 pair2 n).trans
    (card_rec R2 (fun _ _ => (0, true)) (fun _ => (0, true)) (fun _ => rfl)
      (fun _ _ => Nat.zero_le _) step2 n)

private theorem count3 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.eq, true, true⟩,
      ⟨.eq, true, false⟩, ⟨.eq, false, true⟩} = wilfCount := by
  funext n
  rw [count_eq_card _ R3 pair3, card_eq_sum, ← sum_factorial_eq]
  refine Finset.sum_congr rfl fun V hV => ?_
  have hV' : V ⊆ Finset.range n := Finset.mem_powerset.1 hV
  rw [q3_card n V ∅ hV' (Finset.disjoint_empty_right V), prodCount_empty n V hV']

private theorem count4 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
      ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} = wilfCount :=
  funext fun n => (count_eq_card _ R4 pair4 n).trans
    (card_rec R4 (fun _ i => (i.val, true)) (fun n => (n, true)) (fun _ => rfl)
      (fun _ _ => le_rfl) step4 n)

private theorem count5 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
      ⟨.lt, false, true⟩, ⟨.gt, false, true⟩} = wilfCount :=
  funext fun n => (count_eq_card _ R5 pair5 n).trans
    (card_rec R5 (fun _ _ => (0, false)) (fun _ => (0, true)) (fun _ => rfl)
      (fun _ _ => Nat.zero_le _) step5 n)

private theorem count6 :
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
      ⟨.lt, false, true⟩, ⟨.gt, false, true⟩} = wilfCount :=
  funext fun n => (count_eq_card _ R6 pair6 n).trans
    (card_rec R6 (fun _ _ => (0, false)) (fun _ => (0, true)) (fun _ => rfl)
      (fun _ _ => Nat.zero_le _) step6 n)

private theorem count7 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.eq, true, true⟩,
      ⟨.eq, true, false⟩, ⟨.lt, true, false⟩} = wilfCount := by
  funext n
  rw [count_eq_card _ R7 pair7, card_eq_sum, ← sum_factorial_eq]
  exact Finset.sum_congr rfl fun V hV => q7_card n V (Finset.mem_powerset.1 hV)

end signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0

/-- **Mansour–Safadi Theorem 14.** Write $\bar{I}_n(B)$ for the set of signed inversion
sequences of length $n$ that avoid every length-2 signed pattern in $B$, where a pattern is
one of $00$, $01$, $10$ with a bar over each barred letter. Let
$B_1 = \{\bar{1}0, \bar{0}\bar{1}, 0\bar{1}, 0\bar{0}, 1\bar{0}\}$,
$B_2 = \{\bar{1}\bar{0}, \bar{0}\bar{1}, 0\bar{1}, 0\bar{0}, 1\bar{0}\}$,
$B_3 = \{\bar{1}\bar{0}, \bar{1}0, \bar{0}\bar{0}, \bar{0}0, 0\bar{0}\}$,
$B_4 = \{\bar{1}\bar{0}, \bar{0}\bar{0}, 0\bar{1}, 0\bar{0}, 1\bar{0}\}$,
$B_5 = \{\bar{1}\bar{0}, \bar{0}\bar{1}, \bar{0}\bar{0}, 0\bar{1}, 1\bar{0}\}$,
$B_6 = \{\bar{1}0, \bar{0}\bar{1}, \bar{0}\bar{0}, 0\bar{1}, 1\bar{0}\}$, and
$B_7 = \{\bar{1}\bar{0}, \bar{1}0, \bar{0}\bar{0}, \bar{0}0, \bar{0}1\}$.
Then for every $n \ge 0$,
$|\bar{I}_n(B_1)| = |\bar{I}_n(B_2)| = |\bar{I}_n(B_3)| = |\bar{I}_n(B_4)| = |\bar{I}_n(B_5)| =
|\bar{I}_n(B_6)| = |\bar{I}_n(B_7)|$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 14 (`integers-2026-A74-thm-14`). -/
public theorem signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0 :
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩,
          ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.eq, true, true⟩,
          ⟨.eq, true, false⟩, ⟨.eq, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.eq, true, true⟩,
        ⟨.eq, true, false⟩, ⟨.eq, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
          ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
          ⟨.lt, false, true⟩, ⟨.gt, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
        ⟨.lt, false, true⟩, ⟨.gt, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
          ⟨.lt, false, true⟩, ⟨.gt, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
        ⟨.lt, false, true⟩, ⟨.gt, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.eq, true, true⟩,
          ⟨.eq, true, false⟩, ⟨.lt, true, false⟩}
    := by
  open signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0 in
  exact ⟨count1.trans count2.symm, count2.trans count3.symm, count3.trans count4.symm,
    count4.trans count5.symm, count5.trans count6.symm, count6.trans count7.symm⟩

end

end MetaMathlibExt
