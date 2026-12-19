/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2

/-!
# Signed inversion sequences in class C15

The seven avoidance counts in class C15 equal `2 ^ n`. We use bijections with Boolean words
and recurrences obtained by removing a zero, then prove the generating-function identity
coefficientwise.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C15).
-/

namespace MetaMathlibExt

open Nat PowerSeries

private abbrev E := ℕ × Bool
private def A (R : E → E → Prop) (n : ℕ) :=
  {e : Fin n → E // (∀ i, (e i).1 ≤ i.val) ∧ ∀ i j, i < j → R (e i) (e j)}
private instance finiteA (R : E → E → Prop) (n : ℕ) : Finite (A R n) :=
  Finite.of_injective
    (fun (e : A R n) (i : Fin n) =>
      ((⟨(e.val i).1, Nat.lt_succ_of_le (e.property.1 i)⟩ : Fin (i.val + 1)), (e.val i).2))
    (by
      intro e f h
      apply Subtype.ext
      funext i
      exact Prod.ext (congrArg (fun a => (a i).1.val) h) (congrArg (fun a => (a i).2) h))
private theorem countRel (B : Finset SignedPattern2) (R : E → E → Prop)
    (h : ∀ x y, ⟨compare x.1 y.1, x.2, y.2⟩ ∉ B ↔ R x y) (n : ℕ) :
    signedInvAvoidCount B n = Nat.card (A R n) := by
  rw [signedInvAvoidCount_eq_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro e
  apply and_congr_right'
  constructor
  · intro ha i j hij
    exact (h _ _).mp fun hm => ha _ hm ⟨i, j, hij, rfl, rfl, rfl⟩
  · rintro ha p hm ⟨i, j, hij, ho, hs, ht⟩
    apply (h _ _).mpr (ha i j hij)
    simpa only [ho, hs, ht] using hm
private theorem firstZero (R : E → E → Prop) (n : ℕ) (e : A R (n + 1)) :
    (e.val 0).1 = 0 := Nat.eq_zero_of_le_zero (e.property.1 0)
private theorem consBound (n : ℕ) (e : Fin n → E) (b : Bool)
    (he : ∀ i, (e i).1 ≤ i.val + 1) :
    ∀ i, (Fin.cons (α := fun _ => E) (0, b) e i).1 ≤ i.val := by
  intro i
  induction i using Fin.cases with
  | zero => simp
  | succ i => simpa using he i
private theorem consPair (R : E → E → Prop) (n : ℕ) (e : Fin n → E) (b : Bool)
    (he : ∀ i j, i < j → R (e i) (e j)) (hb : ∀ i, R (0, b) (e i)) :
    ∀ i j, i < j →
      R (Fin.cons (α := fun _ => E) (0, b) e i) (Fin.cons (α := fun _ => E) (0, b) e j) := by
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact (lt_irrefl _ hij).elim
    | succ j => simpa using hb j
  | succ i =>
    induction j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j => simpa using he i j (Fin.succ_lt_succ_iff.mp hij)
private theorem snocPair (R : E → E → Prop) (n : ℕ) (e : Fin n → E) (x : E)
    (he : ∀ i j, i < j → R (e i) (e j)) (hx : ∀ i, R (e i) x) :
    ∀ i j, i < j → R (Fin.snoc (α := fun _ => E) e x i) (Fin.snoc (α := fun _ => E) e x j) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => exact (lt_irrefl _ hij).elim
    | cast i => simpa using hx i
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact ((Fin.le_last _).not_gt hij).elim
    | cast i => simpa using he i j (Fin.castSucc_lt_castSucc_iff.mp hij)
private theorem cardSplit (R : E → E → Prop) (n : ℕ) (p : A R n → Prop) :
    Nat.card (A R n) = Nat.card {e : A R n // p e} + Nat.card {e : A R n // ¬ p e} := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl p), Nat.card_sum]

private def B5 : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩, ⟨.lt, false, false⟩}
private theorem b5count (n : ℕ) : signedInvAvoidCount B5 n = 2 ^ n := by
  have pair (x y : E) :
      ⟨compare x.1 y.1, x.2, y.2⟩ ∉ B5 ↔ y.1 ≤ x.1 := by
    cases x.2 <;> cases y.2 <;>
      simp [B5, SignedPattern2.mk.injEq, compare_lt_iff_lt]
  rw [countRel B5 (fun x y => y.1 ≤ x.1) pair]
  let f : A (fun x y => y.1 ≤ x.1) n ≃ (Fin n → Bool) :=
    { toFun := fun e i => (e.val i).2
      invFun := fun b => ⟨fun i => (0, b i), fun _ => Nat.zero_le _, fun _ _ _ => le_rfl⟩
      left_inv := fun e => by
        apply Subtype.ext
        funext i
        change (0, (e.val i).2) = e.val i
        refine Prod.ext ?_ rfl
        change 0 = (e.val i).1
        by_cases hn : n = 0
        · subst n; exact i.elim0
        · have hz : (e.val ⟨0, Nat.pos_of_ne_zero hn⟩).1 = 0 :=
            Nat.eq_zero_of_le_zero (e.property.1 ⟨0, Nat.pos_of_ne_zero hn⟩)
          by_cases hi : i.val = 0
          · have hie : i = ⟨0, Nat.pos_of_ne_zero hn⟩ := Fin.ext hi
            simpa only [hie] using hz.symm
          · have hp := e.property.2 ⟨0, Nat.pos_of_ne_zero hn⟩ i
                (by change 0 < i.val; exact Nat.pos_of_ne_zero hi)
            omega
      right_inv := fun _ => rfl }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card]
  simp

private def D (n : ℕ) :=
  {e : Fin n → ℕ // (∀ i, e i ≤ i.val + 1) ∧ Function.Injective e}
private instance finiteD (n : ℕ) : Finite (D n) :=
  Finite.of_injective
    (fun e : D n => fun i =>
      (⟨e.val i, by have := e.property.1 i; omega⟩ : Fin (i.val + 2)))
    (by intro e f h; exact Subtype.ext (funext fun i => congrArg (fun a => (a i).val) h))
private def up (a v : ℕ) : ℕ := if a ≤ v then v + 1 else v
private def down (a v : ℕ) : ℕ := if a < v then v - 1 else v
private theorem down_up (a v : ℕ) : down a (up a v) = v := by
  simp only [up, down]; split_ifs <;> omega
private theorem up_down (a v : ℕ) (h : v ≠ a) : up a (down a v) = v := by
  simp only [up, down]; split_ifs <;> omega
private theorem up_ne (a v : ℕ) : up a v ≠ a := by
  simp only [up]; split_ifs <;> omega
private theorem up_inj (a : ℕ) : Function.Injective (up a) :=
  Function.LeftInverse.injective (down_up a)
private def dStep (n : ℕ) : D (n + 1) ≃ Fin 2 × D n where
  toFun e := (⟨e.val 0, by have h := e.property.1 0; simp only [Fin.val_zero] at h; omega⟩,
    ⟨fun i => down (e.val 0) (e.val i.succ),
      fun i => by
        have ha := e.property.1 0
        simp only [Fin.val_zero] at ha
        have hb := e.property.1 i.succ
        simp only [down]
        split_ifs <;> simp only [Fin.val_succ] at hb <;> omega,
      fun i j h => by
        have hi : e.val i.succ ≠ e.val 0 :=
          fun he => (Fin.succ_ne_zero i) (e.property.2 he)
        have hj : e.val j.succ ≠ e.val 0 :=
          fun he => (Fin.succ_ne_zero j) (e.property.2 he)
        have hv := congrArg (up (e.val 0)) h
        rw [up_down _ _ hi, up_down _ _ hj] at hv
        exact Fin.succ_inj.mp (e.property.2 hv)⟩)
  invFun a := ⟨Fin.cons (α := fun _ => ℕ) a.1.val (fun i => up a.1.val (a.2.val i)),
    (by
      intro i
      induction i using Fin.cases with
      | zero => simpa using Nat.le_of_lt_succ a.1.isLt
      | succ i =>
        have h := a.2.property.1 i
        simp only [Fin.cons_succ, Fin.val_succ, up]
        split_ifs <;> omega),
    (by
      intro i j h
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => rfl
        | succ j => exact (up_ne a.1.val (a.2.val j) h.symm).elim
      | succ i =>
        induction j using Fin.cases with
        | zero => exact (up_ne a.1.val (a.2.val i) h).elim
        | succ j => exact congrArg Fin.succ (a.2.property.2 (up_inj a.1.val h)))⟩
  left_inv e := by
    apply Subtype.ext
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      exact up_down _ _ (fun h => (Fin.succ_ne_zero i) (e.property.2 h))
  right_inv a := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext i
      exact down_up _ _
private theorem dCount (n : ℕ) : Nat.card (D n) = 2 ^ n := by
  induction n with
  | zero =>
    have h : D 0 ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
        left_inv := fun e => Subtype.ext (funext fun i => i.elim0)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr h]
    simp
  | succ n ih =>
    rw [Nat.card_congr (dStep n), Nat.card_prod, Nat.card_fin, ih, pow_succ]
    omega

private def B7 : Finset SignedPattern2 :=
  {⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.eq, false, true⟩, ⟨.eq, false, false⟩}
private theorem distinct_index (n : ℕ) (e : Fin n → E)
    (hb : ∀ i, (e i).1 ≤ i.val)
    (hd : ∀ i j, i < j → (e i).1 ≠ (e j).1) : ∀ i, (e i).1 = i.val := by
  have h : ∀ k, ∀ i : Fin n, i.val = k → (e i).1 = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hi
      have hb := hb i
      by_cases he : (e i).1 = k
      · exact he
      · have hl : (e i).1 < k := by omega
        let j : Fin n := ⟨(e i).1, by omega⟩
        have hj := ih (e i).1 hl j rfl
        have hp := hd j i (by change (e i).1 < i.val; omega)
        exact (hp hj).elim
  exact fun i => h i.val i rfl
private theorem b7count (n : ℕ) : signedInvAvoidCount B7 n = 2 ^ n := by
  have pair (x y : E) :
      ⟨compare x.1 y.1, x.2, y.2⟩ ∉ B7 ↔ x.1 ≠ y.1 := by
    cases x.2 <;> cases y.2 <;>
      simp [B7, SignedPattern2.mk.injEq]
  rw [countRel B7 (fun x y => x.1 ≠ y.1) pair]
  let f : A (fun x y => x.1 ≠ y.1) n ≃ (Fin n → Bool) :=
    { toFun := fun e i => (e.val i).2
      invFun := fun b => ⟨fun i => (i.val, b i), fun _ => le_rfl,
        fun i j hij => by change i.val ≠ j.val; exact (Fin.lt_def.mp hij).ne⟩
      left_inv := fun e => by
        apply Subtype.ext
        funext i
        exact Prod.ext (distinct_index n e.val e.property.1 e.property.2 i).symm rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card]
  simp

private def BC (b : Bool) : Finset SignedPattern2 :=
  if b then {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.eq, false, true⟩, ⟨.eq, false, false⟩}
  else {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩, ⟨.eq, false, false⟩}
private def RC (b : Bool) (x y : E) : Prop :=
  if b then
    (x.2 = true → y.2 = true → y.1 < x.1) ∧
      (x.2 = false → x.1 ≠ y.1) ∧ (y.2 = true → x.1 ≠ y.1)
  else (y.2 = true → y.1 ≤ x.1) ∧ (x.2 = y.2 → x.1 ≠ y.1)
private theorem cPair (b : Bool) (x y : E) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ BC b ↔ RC b x y := by
  cases b <;> cases hx : x.2 <;> cases hy : y.2 <;>
    simp [BC, RC, SignedPattern2.mk.injEq, compare_lt_iff_lt, hx, hy]; omega
private theorem cTrueTail (b : Bool) (n : ℕ) (e : A (RC b) (n + 1))
    (h : (e.val 0).2 = true) (i : Fin n) : (e.val i.succ).2 = false := by
  have hp := e.property.2 0 i.succ (Fin.succ_pos i)
  have hz := firstZero _ _ e
  cases b <;> cases hi : (e.val i.succ).2 <;> simp_all [RC]; omega
private theorem cTrueDistinct (b : Bool) (n : ℕ) (e : A (RC b) (n + 1))
    (h : (e.val 0).2 = true) : Function.Injective (fun i : Fin n => (e.val i.succ).1) := by
  intro i j he
  have hi := cTrueTail b n e h i
  have hj := cTrueTail b n e h j
  rcases lt_trichotomy i j with hij | hij | hij
  · have hp := e.property.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    cases b <;> simp_all [RC]
  · exact hij
  · have hp := e.property.2 j.succ i.succ (Fin.succ_lt_succ_iff.mpr hij)
    cases b <;> simp_all [RC]
private def cTrue (b : Bool) (n : ℕ) :
    {e : A (RC b) (n + 1) // (e.val 0).2 = true} ≃ D n where
  toFun e := ⟨fun i => (e.val.val i.succ).1,
    fun i => e.val.property.1 i.succ, cTrueDistinct b n e.val e.property⟩
  invFun e := ⟨⟨Fin.cons (α := fun _ => E) (0, true) (fun i => (e.val i, false)),
    consBound n _ true e.property.1,
    consPair (RC b) n _ true
      (by
        intro i j hij
        have hn : e.val i ≠ e.val j := fun h => (_root_.ne_of_lt hij) (e.property.2 h)
        cases b <;> simpa [RC] using hn)
      (by intro i; cases b <;> simp [RC])⟩, rfl⟩
  left_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    induction i using Fin.cases with
    | zero => exact Prod.ext (firstZero _ _ e.val).symm e.property.symm
    | succ i => exact Prod.ext rfl (cTrueTail b n e.val e.property i).symm
  right_inv e := rfl
private def cUp (b : Bool) (x : E) : E :=
  (if b || !x.2 then x.1 + 1 else x.1, x.2)
private def cDown (b : Bool) (x : E) : E :=
  (if b || !x.2 then x.1 - 1 else x.1, x.2)
private theorem cBarZero (n : ℕ) (e : A (RC false) n) (i : Fin n)
    (hi : (e.val i).2 = true) : (e.val i).1 = 0 := by
  let z : Fin n := ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  have hz : (e.val z).1 = 0 := Nat.eq_zero_of_le_zero (e.property.1 z)
  by_cases he : i.val = 0
  · have hie : i = z := Fin.ext he
    simpa only [hie] using hz
  · have hp := e.property.2 z i (by change 0 < i.val; omega)
    have hl := hp.1 hi
    omega
private theorem cUpPair (b : Bool) (x y : E)
    (hx : b = false → x.2 = true → x.1 = 0)
    (hy : b = false → y.2 = true → y.1 = 0)
    (h : RC b x y) : RC b (cUp b x) (cUp b y) := by
  cases b <;> cases hs : x.2 <;> cases ht : y.2 <;>
    simp_all [RC, cUp]
private theorem cDownPair (b : Bool) (x y : E)
    (hx : (b = true ∨ x.2 = false) → 0 < x.1)
    (hy : (b = true ∨ y.2 = false) → 0 < y.1)
    (hxz : b = false → x.2 = true → x.1 = 0)
    (hyz : b = false → y.2 = true → y.1 = 0)
    (h : RC b x y) : RC b (cDown b x) (cDown b y) := by
  cases b <;> cases hs : x.2 <;> cases ht : y.2 <;>
    simp_all [RC, cDown] <;> omega
private theorem cFalsePositive (b : Bool) (n : ℕ) (e : A (RC b) (n + 1))
    (h : (e.val 0).2 = false) (i : Fin n) :
    (b = true ∨ (e.val i.succ).2 = false) → 0 < (e.val i.succ).1 := by
  have hp := e.property.2 0 i.succ (Fin.succ_pos i)
  have hz := firstZero _ _ e
  cases b <;> cases hi : (e.val i.succ).2 <;> simp_all [RC] <;> omega
private theorem cUpDown (b : Bool) (x : E)
    (h : (b = true ∨ x.2 = false) → 0 < x.1) : cUp b (cDown b x) = x := by
  rcases x with ⟨v, s⟩
  cases b <;> cases s <;> simp_all [cUp, cDown] <;> omega
private theorem cDownUp (b : Bool) (x : E) : cDown b (cUp b x) = x := by
  rcases x with ⟨v, s⟩
  cases b <;> cases s <;> simp [cUp, cDown]
private def cFalse (b : Bool) (n : ℕ) :
    {e : A (RC b) (n + 1) // (e.val 0).2 = false} ≃ A (RC b) n where
  toFun e := ⟨fun i => cDown b (e.val.val i.succ),
    (by
      intro i
      have hp := cFalsePositive b n e.val e.property i
      have hb := e.val.property.1 i.succ
      have hz : b = false → (e.val.val i.succ).2 = true →
          (e.val.val i.succ).1 = 0 := by
        intro h; subst b; exact cBarZero (n + 1) e.val i.succ
      cases b <;> cases hi : (e.val.val i.succ).2 <;>
        simp_all [cDown, Fin.val_succ]),
    fun i j hij => cDownPair b _ _ (cFalsePositive b n e.val e.property i)
      (cFalsePositive b n e.val e.property j)
      (by intro h; subst b; exact cBarZero (n + 1) e.val i.succ)
      (by intro h; subst b; exact cBarZero (n + 1) e.val j.succ)
      (e.val.property.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))⟩
  invFun e := ⟨⟨Fin.cons (α := fun _ => E) (0, false) (fun i => cUp b (e.val i)),
    consBound n _ false (by
      intro i
      have hb := e.property.1 i
      cases b <;> cases hi : (e.val i).2 <;> simp [cUp, hi] <;> omega),
    consPair (RC b) n _ false
      (fun i j hij => cUpPair b _ _
        (by intro hb; subst b; exact cBarZero n e i)
        (by intro hb; subst b; exact cBarZero n e j) (e.property.2 i j hij))
      (by
        intro i
        have hz : b = false → (e.val i).2 = true → (e.val i).1 = 0 := by
          intro hb; subst b; exact cBarZero n e i
        cases b <;> cases hi : (e.val i).2 <;> simp_all [RC, cUp])⟩, rfl⟩
  left_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    induction i using Fin.cases with
    | zero => exact Prod.ext (firstZero _ _ e.val).symm e.property.symm
    | succ i => exact cUpDown b _ (cFalsePositive b n e.val e.property i)
  right_inv e := by
    apply Subtype.ext
    funext i
    exact cDownUp b (e.val i)
private theorem cCount (b : Bool) (n : ℕ) : signedInvAvoidCount (BC b) n = 2 ^ n := by
  have hc (n : ℕ) := countRel (BC b) (RC b) (cPair b) n
  induction n with
  | zero => simp [signedInvAvoidCount_zero]
  | succ n ih =>
    have hf : {e : A (RC b) (n + 1) // ¬ (e.val 0).2 = true} ≃
        {e : A (RC b) (n + 1) // (e.val 0).2 = false} :=
      Equiv.subtypeEquivRight (fun e => by cases h : (e.val 0).2 <;> simp)
    rw [hc, cardSplit (RC b) (n + 1) (fun e => (e.val 0).2 = true),
      Nat.card_congr (cTrue b n), Nat.card_congr hf, Nat.card_congr (cFalse b n),
      dCount, ← hc, ih, pow_succ]
    omega

private def B6 : Finset SignedPattern2 :=
  {⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩, ⟨.eq, false, false⟩}
private def R6 (x y : E) : Prop :=
  (x.2 = true → x.1 ≠ y.1) ∧
    (x.2 = false → y.2 = false → x.1 ≠ y.1) ∧
    (x.2 = false → y.2 = true → y.1 ≤ x.1)
private theorem sixPair (x y : E) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ B6 ↔ R6 x y := by
  cases hx : x.2 <;> cases hy : y.2 <;>
    simp [B6, R6, SignedPattern2.mk.injEq, compare_lt_iff_lt, hx, hy]
private theorem six_c (x y : E) (hx : x.2 = true → x.1 = 0)
    (hy : y.2 = true → y.1 = 0) (hpos : y.2 = false → 0 < y.1) :
    R6 x y ↔ RC false x y := by
  cases hs : x.2 <;> cases ht : y.2 <;> simp_all [R6, RC]; omega
private theorem sixBarZero (n : ℕ) (e : A R6 (n + 1))
    (h : (e.val 0).2 = false) (i : Fin (n + 1)) (hi : (e.val i).2 = true) :
    (e.val i).1 = 0 := by
  by_cases hz : i = 0
  · subst i; simp_all
  · have hp := e.property.2 0 i (Fin.pos_iff_ne_zero.mpr hz)
    have hf := firstZero _ _ e
    have hl := hp.2.2 h hi
    omega
private theorem sixFalsePositive (n : ℕ) (e : A R6 (n + 1))
    (h : (e.val 0).2 = false) (j : Fin (n + 1)) (hj : 0 < j)
    (hs : (e.val j).2 = false) : 0 < (e.val j).1 := by
  have hp := e.property.2 0 j hj
  have hf := firstZero _ _ e
  have hn := hp.2.1 h hs
  omega
private def sixFalse (n : ℕ) :
    {e : A R6 (n + 1) // (e.val 0).2 = false} ≃
      {e : A (RC false) (n + 1) // (e.val 0).2 = false} where
  toFun e := ⟨⟨e.val.val, e.val.property.1,
    fun i j hij => (six_c _ _
      (sixBarZero n e.val e.property i) (sixBarZero n e.val e.property j)
      (sixFalsePositive n e.val e.property j ((Fin.zero_le i).trans_lt hij))).mp
        (e.val.property.2 i j hij)⟩, e.property⟩
  invFun e := ⟨⟨e.val.val, e.val.property.1, (by
    intro i j hij
    apply (six_c _ _ (cBarZero (n + 1) e.val i) (cBarZero (n + 1) e.val j) ?_).mpr
      (e.val.property.2 i j hij)
    intro hs
    have hp := e.val.property.2 0 j ((Fin.zero_le i).trans_lt hij)
    have hz := firstZero _ _ e.val
    have hn := hp.2 (e.property.trans hs.symm)
    omega)⟩, e.property⟩
  left_inv e := rfl
  right_inv e := rfl
private def allUp (x : E) : E := (x.1 + 1, x.2)
private def allDown (x : E) : E := (x.1 - 1, x.2)
private theorem sixUpPair (x y : E) (h : R6 x y) : R6 (allUp x) (allUp y) := by
  simpa [R6, allUp] using h
private theorem sixDownPair (x y : E) (hx : 0 < x.1) (hy : 0 < y.1)
    (h : R6 x y) : R6 (allDown x) (allDown y) := by
  cases hs : x.2 <;> cases ht : y.2 <;> simp_all [R6, allDown] <;> omega
private theorem sixTruePositive (n : ℕ) (e : A R6 (n + 1))
    (h : (e.val 0).2 = true) (i : Fin n) : 0 < (e.val i.succ).1 := by
  have hp := e.property.2 0 i.succ (Fin.succ_pos i)
  have hz := firstZero _ _ e
  have hn := hp.1 h
  omega
private def sixTrue (n : ℕ) :
    {e : A R6 (n + 1) // (e.val 0).2 = true} ≃ A R6 n where
  toFun e := ⟨fun i => allDown (e.val.val i.succ),
    (by intro i; have hb := e.val.property.1 i.succ; simp only [allDown];
        simp only [Fin.val_succ] at hb; omega),
    fun i j hij => sixDownPair _ _ (sixTruePositive n e.val e.property i)
      (sixTruePositive n e.val e.property j)
      (e.val.property.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))⟩
  invFun e := ⟨⟨Fin.cons (α := fun _ => E) (0, true) (fun i => allUp (e.val i)),
    consBound n _ true (fun i => Nat.add_le_add_right (e.property.1 i) 1),
    consPair R6 n _ true (fun i j hij => sixUpPair _ _ (e.property.2 i j hij))
      (by intro i; simp [R6, allUp])⟩, rfl⟩
  left_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    induction i using Fin.cases with
    | zero => exact Prod.ext (firstZero _ _ e.val).symm e.property.symm
    | succ i =>
      change ((e.val.val i.succ).1 - 1 + 1, (e.val.val i.succ).2) = e.val.val i.succ
      exact Prod.ext (by have := sixTruePositive n e.val e.property i; omega) rfl
  right_inv e := by
    apply Subtype.ext
    funext i
    change ((e.val i).1 + 1 - 1, (e.val i).2) = e.val i
    simp
private theorem sixCount (n : ℕ) : signedInvAvoidCount B6 n = 2 ^ n := by
  have hc (n : ℕ) := countRel B6 R6 sixPair n
  induction n with
  | zero => simp [signedInvAvoidCount_zero]
  | succ n ih =>
    have hf : {e : A R6 (n + 1) // ¬ (e.val 0).2 = true} ≃
        {e : A R6 (n + 1) // (e.val 0).2 = false} :=
      Equiv.subtypeEquivRight (fun e => by cases h : (e.val 0).2 <;> simp)
    rw [hc, cardSplit R6 (n + 1) (fun e => (e.val 0).2 = true),
      Nat.card_congr (sixTrue n), Nat.card_congr hf, Nat.card_congr (sixFalse n),
      Nat.card_congr (cFalse false n), ← countRel (BC false) (RC false) (cPair false),
      cCount, ← hc, ih, pow_succ]
    omega

private def BA (b : Bool) : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.eq, true, !b⟩, ⟨.lt, true, false⟩,
    ⟨if b then .eq else .lt, false, false⟩}
private def RA (b : Bool) (x y : E) : Prop :=
  (x.2 = true → y.1 ≤ x.1) ∧
    (x.2 = true → x.1 = y.1 → y.2 = b) ∧
    (x.2 = false → y.2 = false → if b then x.1 ≠ y.1 else y.1 ≤ x.1)
private theorem aPair (b : Bool) (x y : E) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ BA b ↔ RA b x y := by
  cases b <;> cases hx : x.2 <;> cases hy : y.2 <;>
    simp [BA, RA, SignedPattern2.mk.injEq, compare_lt_iff_lt, hx, hy]; omega
private def Z (n : ℕ) (e : Fin n → E) : Prop := ∃ i, (e i).1 = 0 ∧ (e i).2 = true
private noncomputable def aSign (b : Bool) (n : ℕ) (e : Fin n → E) : Bool := by
  classical
  exact if Z n e then b else true
private theorem aPlainZero (n : ℕ) (e : A (RA false) n) (i : Fin n)
    (hi : (e.val i).2 = false) : (e.val i).1 = 0 := by
  let z : Fin n := ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  have hz : (e.val z).1 = 0 := Nat.eq_zero_of_le_zero (e.property.1 z)
  by_cases he : i.val = 0
  · have hie : i = z := Fin.ext he
    simpa only [hie] using hz
  · have hp := e.property.2 z i (by change 0 < i.val; omega)
    cases hs : (e.val z).2
    · have hl := hp.2.2 hs hi
      change (e.val i).1 ≤ (e.val z).1 at hl
      omega
    · have hl := hp.1 hs
      omega
private theorem aSnocAllowed (b : Bool) (n : ℕ) (e : A (RA b) n) (i : Fin n) :
    RA b (e.val i) (0, aSign b n e.val) := by
  classical
  refine ⟨fun _ => Nat.zero_le _, ?_, ?_⟩
  · intro hi he
    have hz : Z n e.val := ⟨i, he, hi⟩
    simp [aSign, hz]
  · cases b
    · simp [RA]
    · simp [aSign]
private noncomputable def aAppend (b : Bool) (n : ℕ) (e : A (RA b) n) :
    {e : A (RA b) (n + 1) // Z (n + 1) e.val} := by
  classical
  refine ⟨⟨Fin.snoc (α := fun _ => E) e.val (0, aSign b n e.val), ?_,
    snocPair (RA b) n e.val _ e.property.2 (aSnocAllowed b n e)⟩, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using e.property.1 i
  · by_cases hz : Z n e.val
    · obtain ⟨i, hi, hs⟩ := hz
      exact ⟨i.castSucc, by simpa using hi, by simpa using hs⟩
    · exact ⟨Fin.last n, by simp, by simp [aSign, hz]⟩
private def aInit (b : Bool) (n : ℕ)
    (e : {e : A (RA b) (n + 1) // Z (n + 1) e.val}) : A (RA b) n :=
  ⟨Fin.init e.val.val, fun i => e.val.property.1 i.castSucc,
    fun i j hij => e.val.property.2 i.castSucc j.castSucc
      (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩
private theorem aLast (b : Bool) (n : ℕ)
    (e : {e : A (RA b) (n + 1) // Z (n + 1) e.val}) :
    e.val.val (Fin.last n) = (0, aSign b n (Fin.init e.val.val)) := by
  classical
  by_cases hz : Z n (Fin.init e.val.val)
  · obtain ⟨i, hi, hs⟩ := hz
    have hp := e.val.property.2 i.castSucc (Fin.last n) i.castSucc_lt_last
    have hl := hp.1 hs
    have hm : (e.val.val (Fin.last n)).1 = 0 := by change (e.val.val i.castSucc).1 = 0 at hi; omega
    have ht := hp.2.1 hs (hi.trans hm.symm)
    have hz' : Z n (Fin.init e.val.val) := ⟨i, hi, hs⟩
    exact Prod.ext hm (by simpa only [aSign, ite_eq_left hz'] using ht)
  · obtain ⟨i, hi, hs⟩ := e.property
    induction i using Fin.lastCases with
    | last => exact Prod.ext hi (by simp [aSign, hz, hs])
    | cast i => exact (hz ⟨i, hi, hs⟩).elim
private noncomputable def aZero (b : Bool) (n : ℕ) :
    A (RA b) n ≃ {e : A (RA b) (n + 1) // Z (n + 1) e.val} where
  toFun := aAppend b n
  invFun := aInit b n
  left_inv e := by
    apply Subtype.ext
    change Fin.init (α := fun _ => E)
      (Fin.snoc (α := fun _ => E) e.val (0, aSign b n e.val)) = e.val
    rw [Fin.init_snoc]
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    change Fin.snoc (α := fun _ => E) (Fin.init e.val.val)
      (0, aSign b n (Fin.init e.val.val)) = e.val.val
    rw [← aLast b n e, Fin.snoc_init_self]
private def aUp (b : Bool) (x : E) : E :=
  (if b || x.2 then x.1 + 1 else x.1, x.2)
private def aDown (b : Bool) (x : E) : E :=
  (if b || x.2 then x.1 - 1 else x.1, x.2)
private theorem aUpPair (b : Bool) (x y : E)
    (hx : b = false → x.2 = false → x.1 = 0)
    (hy : b = false → y.2 = false → y.1 = 0)
    (h : RA b x y) : RA b (aUp b x) (aUp b y) := by
  cases b <;> cases hs : x.2 <;> cases ht : y.2 <;>
    simp_all [RA, aUp]
private theorem aDownPair (b : Bool) (x y : E)
    (hx : (b = true ∨ x.2 = true) → 0 < x.1)
    (hy : (b = true ∨ y.2 = true) → 0 < y.1)
    (hxz : b = false → x.2 = false → x.1 = 0)
    (hyz : b = false → y.2 = false → y.1 = 0)
    (h : RA b x y) : RA b (aDown b x) (aDown b y) := by
  cases b <;> cases hs : x.2 <;> cases ht : y.2 <;>
    simp_all [RA, aDown] <;> omega
private theorem aNoZeroFirst (b : Bool) (n : ℕ)
    (e : {e : A (RA b) (n + 1) // ¬ Z (n + 1) e.val}) : (e.val.val 0).2 = false := by
  cases hs : (e.val.val 0).2
  · rfl
  · exact (e.property ⟨0, firstZero _ _ e.val, hs⟩).elim
private theorem aNoZeroPositive (b : Bool) (n : ℕ)
    (e : {e : A (RA b) (n + 1) // ¬ Z (n + 1) e.val}) (i : Fin n) :
    (b = true ∨ (e.val.val i.succ).2 = true) → 0 < (e.val.val i.succ).1 := by
  have hn : (e.val.val i.succ).2 = true → (e.val.val i.succ).1 ≠ 0 :=
    fun hs hz => e.property ⟨i.succ, hz, hs⟩
  have hp := e.val.property.2 0 i.succ (Fin.succ_pos i)
  have hf := aNoZeroFirst b n e
  have hz := firstZero _ _ e.val
  cases b <;> cases hs : (e.val.val i.succ).2 <;> simp_all [RA] <;> omega
private theorem aDownUp (b : Bool) (x : E) : aDown b (aUp b x) = x := by
  rcases x with ⟨v, s⟩
  cases b <;> cases s <;> simp [aUp, aDown]
private theorem aUpDown (b : Bool) (x : E)
    (h : (b = true ∨ x.2 = true) → 0 < x.1) : aUp b (aDown b x) = x := by
  rcases x with ⟨v, s⟩
  cases b <;> cases s <;> simp_all [aUp, aDown] <;> omega
private def aNoZero (b : Bool) (n : ℕ) :
    {e : A (RA b) (n + 1) // ¬ Z (n + 1) e.val} ≃ A (RA b) n where
  toFun e := ⟨fun i => aDown b (e.val.val i.succ),
    (by
      intro i
      have hp := aNoZeroPositive b n e i
      have hb := e.val.property.1 i.succ
      have hz : b = false → (e.val.val i.succ).2 = false →
          (e.val.val i.succ).1 = 0 := by
        intro h; subst b; exact aPlainZero (n + 1) e.val i.succ
      cases b <;> cases hi : (e.val.val i.succ).2 <;>
        simp_all [aDown, Fin.val_succ]),
    fun i j hij => aDownPair b _ _ (aNoZeroPositive b n e i) (aNoZeroPositive b n e j)
      (by intro h; subst b; exact aPlainZero (n + 1) e.val i.succ)
      (by intro h; subst b; exact aPlainZero (n + 1) e.val j.succ)
      (e.val.property.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))⟩
  invFun e := ⟨⟨Fin.cons (α := fun _ => E) (0, false) (fun i => aUp b (e.val i)),
    consBound n _ false (by
      intro i
      have hb := e.property.1 i
      cases b <;> cases hs : (e.val i).2 <;> simp [aUp, hs] <;> omega),
    consPair (RA b) n _ false
      (fun i j hij => aUpPair b _ _
        (by intro h; subst b; exact aPlainZero n e i)
        (by intro h; subst b; exact aPlainZero n e j) (e.property.2 i j hij))
      (by
        intro i
        have hz : b = false → (e.val i).2 = false → (e.val i).1 = 0 := by
          intro h; subst b; exact aPlainZero n e i
        cases b <;> cases hs : (e.val i).2 <;> simp_all [RA, aUp])⟩, (by
      rintro ⟨i, hi, hs⟩
      induction i using Fin.cases with
      | zero => simp at hs
      | succ i =>
        change (aUp b (e.val i)).1 = 0 at hi
        change (e.val i).2 = true at hs
        simp [aUp, hs] at hi)⟩
  left_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    induction i using Fin.cases with
    | zero => exact Prod.ext (firstZero _ _ e.val).symm (aNoZeroFirst b n e).symm
    | succ i => exact aUpDown b _ (aNoZeroPositive b n e i)
  right_inv e := by
    apply Subtype.ext
    funext i
    exact aDownUp b (e.val i)
private theorem aCount (b : Bool) (n : ℕ) : signedInvAvoidCount (BA b) n = 2 ^ n := by
  have hc (n : ℕ) := countRel (BA b) (RA b) (aPair b) n
  induction n with
  | zero => simp [signedInvAvoidCount_zero]
  | succ n ih =>
    rw [hc, cardSplit (RA b) (n + 1) (fun e => Z (n + 1) e.val),
      ← Nat.card_congr (aZero b n), Nat.card_congr (aNoZero b n), ← hc, ih, pow_succ]
    omega

private theorem aGF : (1 - 2 * PowerSeries.X) * signedInvAvoidGF (BA false) = 1 := by
  rw [two_mul, sub_mul, one_mul, add_mul]
  ext n
  cases n with
  | zero => simp [map_sub, map_add, PowerSeries.coeff_zero_X_mul,
      coeff_signedInvAvoidGF, signedInvAvoidCount_zero]
  | succ n =>
    simp only [map_sub, map_add, PowerSeries.coeff_succ_X_mul, coeff_signedInvAvoidGF,
      aCount, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false, Nat.cast_pow, Nat.cast_ofNat,
      pow_succ, Nat.cast_mul]
    ring

@[expose] public section

/-- **Mansour–Safadi Theorem 3, class C15 (signed patterns 0̄1̄, 0̄0̄, 0̄1, 01).** A signed
inversion sequence of length $n$ is a word $e_1 \cdots e_n$ with $e_k \in \{0, \bar 0, 1, \bar 1,
\dots, k - 1, \overline{k - 1}\}$. It avoids a length-2 signed pattern $\tau_1\tau_2$ (one of $00$,
$01$, $10$, each letter possibly barred) when no $i < j$ have $|e_i|$, $|e_j|$ in the same order as
$|\tau_1|$, $|\tau_2|$ with $e_i$, $e_j$ barred exactly when $\tau_1$, $\tau_2$ are. Write
$\bar I_n(B)$ for the set of signed inversion sequences of length $n$ that avoid every pattern in
$B$, and $F_B(x) = \sum_{n \ge 0} |\bar I_n(B)|\,x^n$ in $\mathbb{Q}[[x]]$. Let
$B_1 = \{\bar 0\bar 1, \bar 0\bar 0, \bar 0 1, 01\}$,
$B_2 = \{\bar 0\bar 1, \bar 0 0, \bar 0 1, 00\}$,
$B_3 = \{\bar 0\bar 1, \bar 0\bar 0, 0\bar 1, 00\}$,
$B_4 = \{\bar 0\bar 1, \bar 0\bar 0, 0\bar 0, 00\}$,
$B_5 = \{\bar 0\bar 1, \bar 0 1, 0\bar 1, 01\}$, $B_6 = \{\bar 0\bar 0, \bar 0 0, 0\bar 1, 00\}$ and
$B_7 = \{\bar 0\bar 0, \bar 0 0, 0\bar 0, 00\}$. Then
$|\bar I_n(B_1)| = |\bar I_n(B_2)| = \cdots = |\bar I_n(B_7)|$ for every $n \ge 0$, and
$(1 - 2x)\,F_{B_1}(x) = 1$, that is, $F_{B_1}(x) = 1/(1 - 2x)$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C15) (`integers-2026-A74-thm-3`). -/
public theorem signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01 :
    signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, true, false⟩,
        ⟨.lt, false, false⟩} =
      signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩,
          ⟨.eq, false, false⟩} ∧
    signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩,
        ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
          ⟨.eq, false, false⟩} ∧
    signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.eq, false, true⟩,
          ⟨.eq, false, false⟩} ∧
    signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.eq, false, true⟩,
        ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩,
          ⟨.lt, false, false⟩} ∧
    signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩,
        ⟨.lt, false, false⟩} =
      signedInvAvoidCount {⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩,
          ⟨.eq, false, false⟩} ∧
    signedInvAvoidCount {⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.eq, false, true⟩,
          ⟨.eq, false, false⟩} ∧
    (1 - 2 * X) * signedInvAvoidGF {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, true, false⟩,
        ⟨.lt, false, false⟩} =
      1
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext n
    simpa [BA] using (aCount false n).trans (aCount true n).symm
  · funext n
    simpa [BA, BC] using (aCount true n).trans (cCount false n).symm
  · funext n
    simpa [BC] using (cCount false n).trans (cCount true n).symm
  · funext n
    simpa [BC, B5] using (cCount true n).trans (b5count n).symm
  · funext n
    simpa [B5, B6] using (b5count n).trans (sixCount n).symm
  · funext n
    simpa [B6, B7] using (sixCount n).trans (b7count n).symm
  · simpa [BA] using aGF

end

end MetaMathlibExt
