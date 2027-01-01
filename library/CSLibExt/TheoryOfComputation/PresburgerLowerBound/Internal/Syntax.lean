/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.PresburgerLowerBoundDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Raw Presburger syntax

Formulas with untyped de Bruijn indices, evaluated in a list of values whose head is the
innermost variable. Every well-scoped raw formula is the code of a formula of `FRLang` with the
same meaning (`Fm.exists_formula`), and the code of a sentence determines the sentence
(`encodeSentence_injective`).
-/

@[expose] public section

namespace Cslib.Logic.PresburgerLowerBound.Internal

open FirstOrder FirstOrder.Language Cslib.Logic.FischerRabinWanted

/- Raw terms; `var i` is the `i`-th innermost variable. -/
inductive Tm
  | var (i : ℕ)
  | zero
  | one
  | add (s t : Tm)

/- Raw formulas. -/
inductive Fm
  | bot
  | eq (s t : Tm)
  | imp (φ ψ : Fm)
  | all (φ : Fm)

namespace Tm

/- The value of a raw term. -/
@[simp] def val : Tm → List ℕ → ℕ
  | var i, e => e.getD i 0
  | zero, _ => 0
  | one, _ => 1
  | add s t, e => s.val e + t.val e

/- All variables are among the `n` innermost ones. -/
@[simp] def Scoped : Tm → ℕ → Prop
  | var i, n => i < n
  | zero, _ => True
  | one, _ => True
  | add s t, n => s.Scoped n ∧ t.Scoped n

/- The binary code of a raw term. -/
@[simp] def enc : Tm → List Bool
  | var i => [false, false] ++ encNat i
  | zero => [true, false, false]
  | one => [true, false, true]
  | add s t => [true, true] ++ s.enc ++ t.enc

/- The same term under one more binder. -/
@[simp] def up : Tm → Tm
  | var i => var (i + 1)
  | zero => zero
  | one => one
  | add s t => add s.up t.up

/- The sum of `n` copies of a term. -/
def smul : ℕ → Tm → Tm
  | 0, _ => zero
  | n + 1, t => add (smul n t) t

/- The numeral of `n`. -/
def num (n : ℕ) : Tm := smul n one

@[simp] theorem val_up (t : Tm) (x : ℕ) (e : List ℕ) : t.up.val (x :: e) = t.val e := by
  induction t <;> simp_all

@[simp] theorem scoped_up (t : Tm) (n : ℕ) : t.up.Scoped (n + 1) ↔ t.Scoped n := by
  induction t <;> simp_all

@[simp] theorem val_smul (n : ℕ) (t : Tm) (e : List ℕ) : (smul n t).val e = n * t.val e := by
  induction n with
  | zero => simp [smul]
  | succ n ih => simp [smul, ih, Nat.succ_mul]

@[simp] theorem val_num (n : ℕ) (e : List ℕ) : (num n).val e = n := by simp [num]

theorem scoped_smul (n : ℕ) {t : Tm} {m : ℕ} (h : t.Scoped m) : (smul n t).Scoped m := by
  induction n <;> simp_all [smul]

@[simp] theorem scoped_num (n m : ℕ) : (num n).Scoped m := scoped_smul n trivial

theorem Scoped.mono {t : Tm} {m n : ℕ} (h : t.Scoped m) (hmn : m ≤ n) : t.Scoped n := by
  induction t with
  | var i => exact lt_of_lt_of_le h hmn
  | zero => trivial
  | one => trivial
  | add s t hs ht => exact ⟨hs h.1, ht h.2⟩

end Tm

namespace Fm

/- Truth of a raw formula in `ℕ`. -/
@[simp] def Holds : Fm → List ℕ → Prop
  | bot, _ => False
  | eq s t, e => s.val e = t.val e
  | imp φ ψ, e => φ.Holds e → ψ.Holds e
  | all φ, e => ∀ x, φ.Holds (x :: e)

/- All free variables are among the `n` innermost ones. -/
@[simp] def Scoped : Fm → ℕ → Prop
  | bot, _ => True
  | eq s t, n => s.Scoped n ∧ t.Scoped n
  | imp φ ψ, n => φ.Scoped n ∧ ψ.Scoped n
  | all φ, n => φ.Scoped (n + 1)

/- The binary code of a raw formula. -/
@[simp] def enc : Fm → List Bool
  | bot => [false, false]
  | eq s t => [false, true] ++ s.enc ++ t.enc
  | imp φ ψ => [true, false] ++ φ.enc ++ ψ.enc
  | all φ => [true, true] ++ φ.enc

/- Negation. -/
def neg (φ : Fm) : Fm := imp φ bot

/- Conjunction. -/
def and (φ ψ : Fm) : Fm := neg (imp φ (neg ψ))

/- Disjunction. -/
def or (φ ψ : Fm) : Fm := imp (neg φ) ψ

/- Existential quantification. -/
def ex (φ : Fm) : Fm := neg (all (neg φ))

/- `φ` with its innermost variable set to the value of `t`. -/
def bind (t : Tm) (φ : Fm) : Fm := all (imp (eq (.var 0) t.up) φ)

@[simp] theorem holds_neg (φ : Fm) (e : List ℕ) : φ.neg.Holds e ↔ ¬ φ.Holds e := Iff.rfl

@[simp] theorem holds_and (φ ψ : Fm) (e : List ℕ) :
    (φ.and ψ).Holds e ↔ φ.Holds e ∧ ψ.Holds e := by simp [and]

@[simp] theorem holds_or (φ ψ : Fm) (e : List ℕ) :
    (φ.or ψ).Holds e ↔ φ.Holds e ∨ ψ.Holds e := by simp [or, or_iff_not_imp_left]

@[simp] theorem holds_ex (φ : Fm) (e : List ℕ) : φ.ex.Holds e ↔ ∃ x, φ.Holds (x :: e) := by
  simp [ex]

@[simp] theorem holds_bind (t : Tm) (φ : Fm) (e : List ℕ) :
    (φ.bind t).Holds e ↔ φ.Holds (t.val e :: e) := by simp [bind]

@[simp] theorem scoped_neg (φ : Fm) (n : ℕ) : φ.neg.Scoped n ↔ φ.Scoped n := by simp [neg]

@[simp] theorem scoped_and (φ ψ : Fm) (n : ℕ) :
    (φ.and ψ).Scoped n ↔ φ.Scoped n ∧ ψ.Scoped n := by simp [and]

@[simp] theorem scoped_or (φ ψ : Fm) (n : ℕ) :
    (φ.or ψ).Scoped n ↔ φ.Scoped n ∧ ψ.Scoped n := by simp [or]

@[simp] theorem scoped_ex (φ : Fm) (n : ℕ) : φ.ex.Scoped n ↔ φ.Scoped (n + 1) := by simp [ex]

@[simp] theorem scoped_bind (t : Tm) (φ : Fm) (n : ℕ) :
    (φ.bind t).Scoped n ↔ t.Scoped n ∧ φ.Scoped (n + 1) := by simp [bind]

theorem Scoped.mono {φ : Fm} {m n : ℕ} (h : φ.Scoped m) (hmn : m ≤ n) : φ.Scoped n := by
  induction φ generalizing m n with
  | bot => trivial
  | eq s t => exact ⟨h.1.mono hmn, h.2.mono hmn⟩
  | imp φ ψ hφ hψ => exact ⟨hφ h.1 hmn, hψ h.2 hmn⟩
  | all φ ih => exact ih (m := m + 1) (n := n + 1) h (by omega)

/- The conjunction of a list of formulas. -/
def conj : List Fm → Fm
  | [] => neg bot
  | φ :: l => φ.and (conj l)

/- The disjunction of a list of formulas. -/
def disj : List Fm → Fm
  | [] => bot
  | φ :: l => φ.or (disj l)

@[simp] theorem holds_conj (l : List Fm) (e : List ℕ) :
    (conj l).Holds e ↔ ∀ φ ∈ l, φ.Holds e := by
  induction l <;> simp_all [conj]

@[simp] theorem holds_disj (l : List Fm) (e : List ℕ) :
    (disj l).Holds e ↔ ∃ φ ∈ l, φ.Holds e := by
  induction l <;> simp_all [disj]

@[simp] theorem scoped_conj (l : List Fm) (n : ℕ) :
    (conj l).Scoped n ↔ ∀ φ ∈ l, φ.Scoped n := by
  induction l <;> simp_all [conj]

@[simp] theorem scoped_disj (l : List Fm) (n : ℕ) :
    (disj l).Scoped n ↔ ∀ φ ∈ l, φ.Scoped n := by
  induction l <;> simp_all [disj]

/- The length of the code of a raw formula. -/
def len (φ : Fm) : ℕ := φ.enc.length

theorem len_imp (φ ψ : Fm) : (imp φ ψ).len = φ.len + ψ.len + 2 := by simp [len]

theorem len_all (φ : Fm) : (all φ).len = φ.len + 2 := by simp [len]

theorem len_neg (φ : Fm) : φ.neg.len = φ.len + 4 := by rw [neg, len_imp]; simp [len]

theorem len_and (φ ψ : Fm) : (φ.and ψ).len = φ.len + ψ.len + 10 := by
  rw [and, len_neg, len_imp, len_neg]; omega

theorem len_or (φ ψ : Fm) : (φ.or ψ).len = φ.len + ψ.len + 6 := by
  rw [or, len_imp, len_neg]; omega

theorem len_ex (φ : Fm) : φ.ex.len = φ.len + 10 := by rw [ex, len_neg, len_all, len_neg]

theorem len_bind (t : Tm) (φ : Fm) : (φ.bind t).len = (eq (.var 0) t.up).len + φ.len + 4 := by
  rw [bind, len_all, len_imp]

end Fm

private theorem Tm.exists_term (t : Tm) {n : ℕ} (h : t.Scoped n) :
    ∃ s : FRLang.Term (Empty ⊕ Fin n), encTerm s = t.enc ∧
      ∀ (v : Empty → ℕ) (xs : Fin n → ℕ) (e : List ℕ),
        (∀ (i : ℕ) (hi : i < n), e.getD i 0 = xs ⟨n - 1 - i, by omega⟩) →
        s.realize (Sum.elim v xs) = t.val e := by
  induction t with
  | var i =>
    have hi : i < n := h
    refine ⟨.var (.inr ⟨n - 1 - i, by omega⟩), ?_, fun v xs e he => ?_⟩
    · simp only [encTerm, Tm.enc]
      congr 2
      omega
    · simp only [Term.realize_var, Sum.elim_inr, Tm.val]
      exact (he i hi).symm
  | zero => exact ⟨.func FRFunc.zero Fin.elim0, by simp [encTerm], fun v xs e _ => rfl⟩
  | one => exact ⟨.func FRFunc.one Fin.elim0, by simp [encTerm], fun v xs e _ => rfl⟩
  | add s t hs ht =>
    obtain ⟨s', hs1, hs2⟩ := hs h.1
    obtain ⟨t', ht1, ht2⟩ := ht h.2
    refine ⟨.func FRFunc.add ![s', t'], by simp [encTerm, hs1, ht1], fun v xs e he => ?_⟩
    simp only [Tm.val, ← hs2 v xs e he, ← ht2 v xs e he]
    rfl

/- A well-scoped raw formula is the code of a formula with the same meaning. -/
theorem Fm.exists_formula (φ : Fm) {n : ℕ} (h : φ.Scoped n) :
    ∃ ψ : FRLang.BoundedFormula Empty n, encFormula ψ = φ.enc ∧
      ∀ (v : Empty → ℕ) (xs : Fin n → ℕ) (e : List ℕ),
        (∀ (i : ℕ) (hi : i < n), e.getD i 0 = xs ⟨n - 1 - i, by omega⟩) →
        (ψ.Realize v xs ↔ φ.Holds e) := by
  induction φ generalizing n with
  | bot => exact ⟨.falsum, rfl, fun _ _ _ _ => Iff.rfl⟩
  | eq s t =>
    obtain ⟨s', hs1, hs2⟩ := s.exists_term h.1
    obtain ⟨t', ht1, ht2⟩ := t.exists_term h.2
    refine ⟨.equal s' t', by simp [encFormula, hs1, ht1], fun v xs e he => ?_⟩
    simp only [Fm.Holds, ← hs2 v xs e he, ← ht2 v xs e he]
    rfl
  | imp φ ψ hφ hψ =>
    obtain ⟨φ', h1, h2⟩ := hφ h.1
    obtain ⟨ψ', h3, h4⟩ := hψ h.2
    refine ⟨.imp φ' ψ', by simp [encFormula, h1, h3], fun v xs e he => ?_⟩
    simp only [Fm.Holds, ← h2 v xs e he, ← h4 v xs e he]
    rfl
  | all φ ih =>
    obtain ⟨φ', h1, h2⟩ := ih (n := n + 1) h
    refine ⟨.all φ', by simp [encFormula, h1], fun v xs e he => ?_⟩
    refine forall_congr' fun x => h2 _ _ _ fun i hi => ?_
    cases i with
    | zero => exact (Fin.snoc_last (α := fun _ => ℕ) x xs).symm
    | succ i =>
      have : (⟨n + 1 - 1 - (i + 1), by omega⟩ : Fin (n + 1)) =
          Fin.castSucc ⟨n - 1 - i, by omega⟩ := by ext; simp; omega
      rw [this, Fin.snoc_castSucc, List.getD_cons_succ, he i (by omega)]

/- A closed raw formula is the code of a sentence that is true exactly when it is. -/
theorem Fm.exists_sentence (φ : Fm) (h : φ.Scoped 0) :
    ∃ ψ : FRLang.Sentence, encodeSentence ψ = φ.enc ∧ (ψ ∈ PATheory ↔ φ.Holds []) := by
  obtain ⟨ψ, h1, h2⟩ := φ.exists_formula h
  refine ⟨ψ, h1, ?_⟩
  rw [PATheory, Set.mem_ofPred_eq, Sentence.Realize, Formula.Realize]
  exact h2 _ _ [] fun i hi => absurd hi (Nat.not_lt_zero i)

private theorem foldl_bits (n : ℕ) :
    ((Nat.toDigits 2 n).map (· == '1')).foldl (fun a b => 2 * a + b.toNat) 0 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_ite (by norm_num)]
    split_ifs with h
    · interval_cases n <;> simp
    · rw [List.map_append, List.foldl_append, ih (n / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
      · have : ((Nat.digitChar 0) == '1').toNat = 0 := by simp
        simp only [h2, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, this]
        omega
      · have : ((Nat.digitChar 1) == '1').toNat = 1 := by simp
        simp only [h2, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, this]
        omega

private theorem unary_inj : ∀ (i j : ℕ) (x y : List Bool), List.replicate i true ++ false :: x =
    List.replicate j true ++ false :: y → i = j ∧ x = y
  | 0, 0, x, y, h => by simpa using h
  | 0, j + 1, x, y, h => by simp [List.replicate_succ] at h
  | i + 1, 0, x, y, h => by simp [List.replicate_succ] at h
  | i + 1, j + 1, x, y, h => by
    obtain ⟨h1, h2⟩ := unary_inj i j x y (by simpa [List.replicate_succ] using h)
    exact ⟨by rw [h1], h2⟩

/-- If the words `encNat m ++ u` and `encNat n ++ v` are equal, then `m = n` and `u = v`. -/
theorem encNat_append_inj {m n : ℕ} {u v : List Bool}
    (h : encNat m ++ u = encNat n ++ v) : m = n ∧ u = v := by
  simp only [encNat, List.append_assoc, List.singleton_append] at h
  obtain ⟨h1, h2⟩ := unary_inj _ _ _ _ h
  obtain ⟨h3, h4⟩ := List.append_inj h2 h1
  exact ⟨by rw [← foldl_bits m, h3, foldl_bits n], h4⟩

private theorem encTerm_append_inj {n : ℕ} (s : FRLang.Term (Empty ⊕ Fin n)) :
    ∀ (t : FRLang.Term (Empty ⊕ Fin n)) {u v : List Bool},
      encTerm s ++ u = encTerm t ++ v → s = t ∧ u = v := by
  induction s with
  | var a =>
    rcases a with a | a
    · exact a.elim
    · intro t u v h
      match t with
      | .var (Sum.inl e) => exact e.elim
      | .var (Sum.inr b) =>
        obtain ⟨h1, h2⟩ := encNat_append_inj (by simpa [encTerm] using h)
        have : a = b := by ext; omega
        exact ⟨by rw [this], h2⟩
      | .func .zero _ => simp [encTerm] at h
      | .func .one _ => simp [encTerm] at h
      | .func .add _ => simp [encTerm] at h
  | func f ts ih =>
    intro t u v h
    cases f with
    | zero =>
      match t with
      | .var (Sum.inl e) => exact e.elim
      | .var (Sum.inr b) => simp [encTerm] at h
      | .func .zero ts' => exact ⟨by rw [Subsingleton.elim ts ts'], by simpa [encTerm] using h⟩
      | .func .one _ => simp [encTerm] at h
      | .func .add _ => simp [encTerm] at h
    | one =>
      match t with
      | .var (Sum.inl e) => exact e.elim
      | .var (Sum.inr b) => simp [encTerm] at h
      | .func .zero _ => simp [encTerm] at h
      | .func .one ts' => exact ⟨by rw [Subsingleton.elim ts ts'], by simpa [encTerm] using h⟩
      | .func .add _ => simp [encTerm] at h
    | add =>
      match t with
      | .var (Sum.inl e) => exact e.elim
      | .var (Sum.inr b) => simp [encTerm] at h
      | .func .zero _ => simp [encTerm] at h
      | .func .one _ => simp [encTerm] at h
      | .func .add ts' =>
        simp only [encTerm, List.append_assoc, List.append_cancel_left_eq] at h
        obtain ⟨h0, h⟩ := ih 0 _ h
        obtain ⟨h1, h⟩ := ih 1 _ h
        refine ⟨congrArg _ (funext fun i => ?_), h⟩
        fin_cases i
        · exact h0
        · exact h1

private theorem encFormula_append_inj {n : ℕ} (φ : FRLang.BoundedFormula Empty n) :
    ∀ (ψ : FRLang.BoundedFormula Empty n) {u v : List Bool},
      encFormula φ ++ u = encFormula ψ ++ v → φ = ψ ∧ u = v := by
  induction φ with
  | falsum => intro ψ u v h; cases ψ with
    | falsum => exact ⟨rfl, by simpa [encFormula] using h⟩
    | rel R => exact nomatch R
    | _ => simp [encFormula] at h
  | equal s t => intro ψ u v h; cases ψ with
    | equal s' t' =>
      simp only [encFormula, List.append_assoc, List.append_cancel_left_eq] at h
      obtain ⟨h1, h⟩ := encTerm_append_inj _ _ h
      obtain ⟨h2, h⟩ := encTerm_append_inj _ _ h
      exact ⟨by rw [h1, h2], h⟩
    | rel R => exact nomatch R
    | _ => simp [encFormula] at h
  | rel R => exact nomatch R
  | imp φ₁ φ₂ ih₁ ih₂ => intro ψ u v h; cases ψ with
    | imp ψ₁ ψ₂ =>
      simp only [encFormula, List.append_assoc, List.append_cancel_left_eq] at h
      obtain ⟨h1, h⟩ := ih₁ _ h
      obtain ⟨h2, h⟩ := ih₂ _ h
      exact ⟨by rw [h1, h2], h⟩
    | rel R => exact nomatch R
    | _ => simp [encFormula] at h
  | all φ ih => intro ψ u v h; cases ψ with
    | all ψ =>
      simp only [encFormula, List.append_assoc, List.append_cancel_left_eq] at h
      obtain ⟨h1, h⟩ := ih _ h
      exact ⟨by rw [h1], h⟩
    | rel R => exact nomatch R
    | _ => simp [encFormula] at h

/- Distinct sentences have distinct codes. -/
theorem encodeSentence_injective : Function.Injective encodeSentence := fun φ ψ h =>
  (encFormula_append_inj φ ψ (u := []) (v := [])
    (by rw [List.append_nil, List.append_nil]; exact h)).1

end Cslib.Logic.PresburgerLowerBound.Internal
