/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.PresburgerProofLength.Internal.Translation
import CSLibExt.TheoryOfComputation.PresburgerLowerBound.Internal.Syntax

/-!
# Formulas as lists of symbols

A formula over `RawLang` is written in prefix notation as a list of symbols (`Tok`), each of which
records how many bound variables are in scope. Such lists are recognized by one pass from the right
with a stack (`parse`, `wfF_iff`), and the operations of the proof calculus act on them symbol by
symbol: the binary code (`bits`), instantiation (`inst`), the test for a free variable (`fresh`) and
the binary code of a formula of `FRLang` (`frBits`).
-/

@[expose] public section

namespace Cslib.Logic.PresburgerProofLength.Internal

open FirstOrder FirstOrder.Language
open Cslib.Logic.FischerRabinWanted Cslib.Logic.PresburgerProofLengthWanted

/- A symbol of a formula: a tag, two numbers and the number of bound variables in scope. -/
abbrev Tok := ℕ × ℕ × ℕ × ℕ

/- The symbols of a term. -/
def tokT {n : ℕ} : RawLang.Term (ℕ ⊕ Fin n) → List Tok
  | .var (.inl x) => [(1, x, 0, n)]
  | .var (.inr i) => [(2, n - 1 - i.val, 0, n)]
  | .func (l := k) c ts => (3, k, c, n) :: (List.finRange k).flatMap fun i => tokT (ts i)

/- The symbols of a formula. -/
def tokF : {n : ℕ} → RawLang.BoundedFormula ℕ n → List Tok
  | n, .falsum => [(4, 0, 0, n)]
  | n, .equal s t => (5, 0, 0, n) :: (tokT s ++ tokT t)
  | n, .rel (l := k) r ts => (6, k, r, n) :: (List.finRange k).flatMap fun i => tokT (ts i)
  | n, .imp φ ψ => (7, 0, 0, n) :: (tokF φ ++ tokF ψ)
  | n, .all φ => (8, 0, 0, n) :: tokF φ

/-! ### The binary code -/

/- The part of the binary code of a formula that comes from a symbol. -/
def bits (t : Tok) : List Bool :=
  if t.1 = 1 then [false, false] ++ encNat t.2.1
  else if t.1 = 2 then [false, true] ++ encNat t.2.1
  else if t.1 = 3 then [true] ++ encNat t.2.1 ++ encNat t.2.2.1
  else if t.1 = 4 then [false, false]
  else if t.1 = 5 then [false, true]
  else if t.1 = 6 then [true, false, false] ++ encNat t.2.1 ++ encNat t.2.2.1
  else if t.1 = 7 then [true, false, true]
  else [true, true]

theorem flatMap_bits_tokT {n : ℕ} (t : RawLang.Term (ℕ ⊕ Fin n)) :
    (tokT t).flatMap bits = encodeExtendedTerm rawCode t := by
  induction t with
  | var x => rcases x with x | i <;> simp [tokT, bits, encodeExtendedTerm]
  | func f ts ih => simp [tokT, bits, encodeExtendedTerm, List.flatMap_assoc, ih]

theorem flatMap_bits_tokF {n : ℕ} (φ : RawLang.BoundedFormula ℕ n) :
    (tokF φ).flatMap bits = encodeExtendedFormula rawCode rawCode φ := by
  induction φ with
  | falsum => simp [tokF, bits, encodeExtendedFormula]
  | equal s t => simp [tokF, bits, encodeExtendedFormula, flatMap_bits_tokT]
  | rel r ts => simp [tokF, bits, encodeExtendedFormula, List.flatMap_assoc, flatMap_bits_tokT]
  | imp φ ψ hφ hψ => simp [tokF, bits, encodeExtendedFormula, hφ, hψ]
  | all φ ih => simp [tokF, bits, encodeExtendedFormula, ih]

private theorem flatMap_append_inj {ι α : Type*} {f g : ι → List α} {l : List ι}
    (h : ∀ i ∈ l, ∀ u v, f i ++ u = g i ++ v → f i = g i ∧ u = v) {u v : List α}
    (he : l.flatMap f ++ u = l.flatMap g ++ v) : (∀ i ∈ l, f i = g i) ∧ u = v := by
  induction l generalizing u v with
  | nil => exact ⟨by simp, by simpa using he⟩
  | cons i l ih =>
    simp only [List.flatMap_cons, List.append_assoc] at he
    obtain ⟨h1, h2⟩ := h i (by simp) _ _ he
    obtain ⟨h3, h4⟩ := ih (fun j hj => h j (by simp [hj])) h2
    exact ⟨by simpa using ⟨h1, h3⟩, h4⟩

private theorem encodeExtendedTerm_append_inj {n : ℕ} (s : RawLang.Term (ℕ ⊕ Fin n)) :
    ∀ (t : RawLang.Term (ℕ ⊕ Fin n)) {u v : List Bool},
      encodeExtendedTerm rawCode s ++ u = encodeExtendedTerm rawCode t ++ v → s = t ∧ u = v := by
  induction s with
  | var a =>
    intro t u v h
    match a, t with
    | .inl x, .var (.inl y) =>
      obtain ⟨rfl, h2⟩ := PresburgerLowerBound.Internal.encNat_append_inj
        (by simpa [encodeExtendedTerm] using h)
      exact ⟨rfl, h2⟩
    | .inr i, .var (.inr j) =>
      obtain ⟨h1, h2⟩ := PresburgerLowerBound.Internal.encNat_append_inj
        (by simpa [encodeExtendedTerm] using h)
      obtain rfl : i = j := by ext; omega
      exact ⟨rfl, h2⟩
    | .inl x, .var (.inr j) => simp [encodeExtendedTerm] at h
    | .inr i, .var (.inl y) => simp [encodeExtendedTerm] at h
    | .inl x, .func c ts => simp [encodeExtendedTerm] at h
    | .inr i, .func c ts => simp [encodeExtendedTerm] at h
  | @func k c ts ih =>
    intro t u v h
    match t with
    | .var (.inl y) => simp [encodeExtendedTerm] at h
    | .var (.inr j) => simp [encodeExtendedTerm] at h
    | .func (l := k') c' ts' =>
      simp only [encodeExtendedTerm, List.append_assoc, List.append_cancel_left_eq] at h
      obtain ⟨rfl, h1⟩ := PresburgerLowerBound.Internal.encNat_append_inj h
      obtain ⟨h2, h3⟩ := PresburgerLowerBound.Internal.encNat_append_inj h1
      obtain rfl : c = c' := h2
      obtain ⟨h4, h5⟩ := flatMap_append_inj (fun i _ u v he => by
        obtain ⟨h6, h7⟩ := ih i (ts' i) he
        exact ⟨by rw [h6], h7⟩) h3
      refine ⟨congrArg _ (funext fun i => ?_), h5⟩
      exact (ih i (ts' i) (u := []) (v := []) (by rw [h4 i (List.mem_finRange i)])).1

private theorem encodeExtendedFormula_append_inj {n : ℕ} (φ : RawLang.BoundedFormula ℕ n) :
    ∀ (ψ : RawLang.BoundedFormula ℕ n) {u v : List Bool},
      encodeExtendedFormula rawCode rawCode φ ++ u = encodeExtendedFormula rawCode rawCode ψ ++ v →
        φ = ψ ∧ u = v := by
  induction φ with
  | falsum => intro ψ u v h; cases ψ with
    | falsum => exact ⟨rfl, by simpa [encodeExtendedFormula] using h⟩
    | _ => simp [encodeExtendedFormula] at h
  | equal s t => intro ψ u v h; cases ψ with
    | equal s' t' =>
      simp only [encodeExtendedFormula, List.append_assoc, List.append_cancel_left_eq] at h
      obtain ⟨h1, h⟩ := encodeExtendedTerm_append_inj _ _ h
      obtain ⟨h2, h⟩ := encodeExtendedTerm_append_inj _ _ h
      exact ⟨by rw [h1, h2], h⟩
    | _ => simp [encodeExtendedFormula] at h
  | @rel n k r ts => intro ψ u v h; cases ψ with
    | rel r' ts' =>
      simp only [encodeExtendedFormula, List.append_assoc, List.append_cancel_left_eq] at h
      obtain ⟨rfl, h1⟩ := PresburgerLowerBound.Internal.encNat_append_inj h
      obtain ⟨h2, h3⟩ := PresburgerLowerBound.Internal.encNat_append_inj h1
      obtain rfl : r = r' := h2
      obtain ⟨h4, h5⟩ := flatMap_append_inj (fun i _ u v he => by
        obtain ⟨h6, h7⟩ := encodeExtendedTerm_append_inj (ts i) (ts' i) he
        exact ⟨by rw [h6], h7⟩) h3
      refine ⟨congrArg _ (funext fun i => ?_), h5⟩
      exact (encodeExtendedTerm_append_inj (ts i) (ts' i) (u := []) (v := [])
        (by rw [h4 i (List.mem_finRange i)])).1
    | _ => simp [encodeExtendedFormula] at h
  | imp φ₁ φ₂ ih₁ ih₂ => intro ψ u v h; cases ψ with
    | imp ψ₁ ψ₂ =>
      simp only [encodeExtendedFormula, List.append_assoc, List.append_cancel_left_eq] at h
      obtain ⟨h1, h⟩ := ih₁ _ h
      obtain ⟨h2, h⟩ := ih₂ _ h
      exact ⟨by rw [h1, h2], h⟩
    | _ => simp [encodeExtendedFormula] at h
  | all φ ih => intro ψ u v h; cases ψ with
    | all ψ =>
      simp only [encodeExtendedFormula, List.append_assoc, List.append_cancel_left_eq] at h
      obtain ⟨h1, h⟩ := ih _ h
      exact ⟨by rw [h1], h⟩
    | _ => simp [encodeExtendedFormula] at h

/- Distinct formulas have distinct codes. -/
theorem encodeExtendedFormula_injective {n : ℕ} : Function.Injective
    (encodeExtendedFormula rawCode rawCode : RawLang.BoundedFormula ℕ n → List Bool) :=
  fun φ ψ h => (encodeExtendedFormula_append_inj φ ψ (u := []) (v := []) (by rw [h])).1

theorem tokF_injective {n : ℕ} :
    Function.Injective (tokF : RawLang.BoundedFormula ℕ n → List Tok) := fun φ ψ h =>
  encodeExtendedFormula_injective (by rw [← flatMap_bits_tokF, h, flatMap_bits_tokF])

/-! ### Recognizing formulas -/

/- The number of parts that a symbol combines. -/
def arity (t : Tok) : ℕ :=
  if t.1 = 3 then t.2.1 else if t.1 = 6 then t.2.1 else if t.1 = 5 then 2 else if t.1 = 7 then 2
  else if t.1 = 8 then 1 else 0

/- The kind of the parts that a symbol combines: `1` for terms and `2` for formulas, with the number
of bound variables in scope. -/
def child (t : Tok) : ℕ × ℕ :=
  (if t.1 = 7 then 2 else if t.1 = 8 then 2 else 1, if t.1 = 8 then t.2.2.2 + 1 else t.2.2.2)

/- The kind of the expression that starts with a symbol. -/
def own (t : Tok) : ℕ × ℕ := (if t.1 < 4 then 1 else 2, t.2.2.2)

/- The numbers of the symbol are allowed for its tag. -/
def side (t : Tok) : Bool :=
  decide (t.1 = 3) || decide (t.1 = 6) || (decide (t.2.2.1 = 0) &&
    (decide (t.1 = 1) || (decide (t.1 = 2) && decide (t.2.1 < t.2.2.2)) ||
      (decide (t.2.1 = 0) && decide (3 < t.1) && decide (t.1 < 9))))

/- One step of the recognition from the right: the stack holds the kinds of the expressions that
have been read; a symbol combines the topmost ones, or is marked as an error by `(0, 0)`. -/
def step (t : Tok) (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if side t && decide (arity t < S.length + 1) &&
    (S.take (arity t)).all (fun x => decide (x = child t))
  then own t :: S.drop (arity t) else (0, 0) :: S

/- The kinds of the expressions of which a list of symbols consists. -/
def parse (u : List Tok) : List (ℕ × ℕ) := u.foldr step []

/- The list `u` consists of the symbols of an expression of the kind `x`. -/
private def Sat (x : ℕ × ℕ) (u : List Tok) : Prop :=
  (x.1 = 1 → ∃ t : RawLang.Term (ℕ ⊕ Fin x.2), tokT t = u) ∧
    (x.1 = 2 → ∃ φ : RawLang.BoundedFormula ℕ x.2, tokF φ = u)

private theorem exists_terms {b : ℕ} (us : List (List Tok))
    (h : ∀ u ∈ us, ∃ t : RawLang.Term (ℕ ⊕ Fin b), tokT t = u) :
    ∃ ts : Fin us.length → RawLang.Term (ℕ ⊕ Fin b),
      (List.finRange us.length).flatMap (fun i => tokT (ts i)) = us.flatten := by
  choose ts hts using fun i : Fin us.length => h us[i] (List.getElem_mem _)
  refine ⟨ts, ?_⟩
  simp only [hts]
  rw [List.flatMap_def]
  congr 1
  exact List.ext_getElem (by simp) (by simp)

private theorem sat_own {t : Tok} {us : List (List Tok)} (h1 : side t = true)
    (h2 : us.length = arity t) (h3 : ∀ u ∈ us, Sat (child t) u) :
    Sat (own t) (t :: us.flatten) := by
  obtain ⟨g, a, c, b⟩ := t
  have hg : g = 3 ∨ g = 6 ∨ (c = 0 ∧ (g = 1 ∨ (g = 2 ∧ a < b) ∨
      (a = 0 ∧ (g = 4 ∨ g = 5 ∨ g = 7 ∨ g = 8)))) := by
    simp only [side, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    omega
  rcases hg with rfl | rfl | ⟨rfl, rfl | ⟨rfl, h4⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩⟩
  · obtain rfl : us.length = a := by simpa [arity] using h2
    obtain ⟨ts, hts⟩ := exists_terms (b := b) us fun u hu => (h3 u hu).1 (by simp [child])
    refine ⟨fun _ => ⟨.func (l := us.length) c ts, ?_⟩, by simp [own]⟩
    simp only [tokT, own, hts]
  · obtain rfl : us.length = a := by simpa [arity] using h2
    obtain ⟨ts, hts⟩ := exists_terms (b := b) us fun u hu => (h3 u hu).1 (by simp [child])
    refine ⟨by simp [own], fun _ => ⟨.rel (l := us.length) c ts, ?_⟩⟩
    simp only [tokF, own, hts]
  · obtain rfl : us = [] := by simpa [arity] using h2
    exact ⟨fun _ => ⟨.var (.inl a), rfl⟩, by simp [own]⟩
  · obtain rfl : us = [] := by simpa [arity] using h2
    refine ⟨fun _ => ⟨.var (.inr ⟨b - 1 - a, by simp only [own]; omega⟩), ?_⟩, by simp [own]⟩
    simp only [tokT, own, List.flatten_nil]
    rw [show b - 1 - (b - 1 - a) = a by omega]
  · obtain rfl : us = [] := by simpa [arity] using h2
    exact ⟨by simp [own], fun _ => ⟨.falsum, rfl⟩⟩
  · obtain ⟨u, v, rfl⟩ : ∃ u v, us = [u, v] := List.length_eq_two.1 (by simpa [arity] using h2)
    obtain ⟨s, rfl⟩ := (h3 u (by simp)).1 (by simp [child])
    obtain ⟨t, rfl⟩ := (h3 v (by simp)).1 (by simp [child])
    exact ⟨by simp [own], fun _ => ⟨.equal s t, by simp [tokF, own, child]⟩⟩
  · obtain ⟨u, v, rfl⟩ : ∃ u v, us = [u, v] := List.length_eq_two.1 (by simpa [arity] using h2)
    obtain ⟨φ, rfl⟩ := (h3 u (by simp)).2 (by simp [child])
    obtain ⟨ψ, rfl⟩ := (h3 v (by simp)).2 (by simp [child])
    exact ⟨by simp [own], fun _ => ⟨.imp φ ψ, by simp [tokF, own, child]⟩⟩
  · obtain ⟨u, rfl⟩ : ∃ u, us = [u] := List.length_eq_one_iff.1 (by simpa [arity] using h2)
    obtain ⟨φ, rfl⟩ := (h3 u (by simp)).2 (by simp [child])
    exact ⟨by simp [own], fun _ => ⟨.all φ, by simp [tokF, own, child]⟩⟩

private theorem exists_parse (u : List Tok) :
    ∃ us, List.Forall₂ Sat (parse u) us ∧ us.flatten = u := by
  induction u with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons t u ih =>
    obtain ⟨us, h1, h2⟩ := ih
    change ∃ us, List.Forall₂ Sat (step t (parse u)) us ∧ us.flatten = t :: u
    unfold step
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨h3, h4⟩, h5⟩ := h
      have hl := h1.length_eq
      refine ⟨(t :: (us.take (arity t)).flatten) :: us.drop (arity t),
        .cons (sat_own h3 (by rw [List.length_take]; omega) fun v hv => ?_)
          (List.forall₂_drop _ h1), ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
        have h6 := List.forall₂_take (arity t) h1
        have h7 := h6.get (i := i) (by rw [h6.length_eq]; exact hi) hi
        rwa [h5 _ (List.get_mem _ _)] at h7
      · rw [List.flatten_cons, List.cons_append, ← List.flatten_append, List.take_append_drop, h2]
    · exact ⟨[t] :: us, .cons ⟨by simp, by simp⟩ h1, by simp [h2]⟩

private theorem foldr_tokT {n : ℕ} (t : RawLang.Term (ℕ ⊕ Fin n)) (S : List (ℕ × ℕ)) :
    (tokT t).foldr step S = (1, n) :: S := by
  induction t generalizing S with
  | var x =>
    rcases x with x | i
    · simp [tokT, step, side, arity, own]
    · have : n - 1 - i.val < n := by have := i.is_lt; omega
      simp [tokT, step, side, arity, own, this]
  | @func k f ts ih =>
    have h : ∀ l : List (Fin k), (l.flatMap fun i => tokT (ts i)).foldr step S =
        List.replicate l.length (1, n) ++ S := by
      intro l
      induction l with
      | nil => rfl
      | cons i l hl => rw [List.flatMap_cons, List.foldr_append, hl, ih]; rfl
    rw [tokT, List.foldr_cons, h, List.length_finRange]
    simp [step, side, arity, own, child]

private theorem foldr_tokF {n : ℕ} (φ : RawLang.BoundedFormula ℕ n) (S : List (ℕ × ℕ)) :
    (tokF φ).foldr step S = (2, n) :: S := by
  induction φ generalizing S with
  | falsum => simp [tokF, step, side, arity, own]
  | equal s t =>
    simp [tokF, List.foldr_append, foldr_tokT, step, side, arity, own, child]
  | @rel n k r ts =>
    have h : ∀ l : List (Fin k), (l.flatMap fun i => tokT (ts i)).foldr step S =
        List.replicate l.length (1, n) ++ S := by
      intro l
      induction l with
      | nil => rfl
      | cons i l hl => rw [List.flatMap_cons, List.foldr_append, hl, foldr_tokT]; rfl
    rw [tokF, List.foldr_cons, h, List.length_finRange]
    simp [step, side, arity, own, child]
  | imp φ ψ hφ hψ => simp [tokF, List.foldr_append, hφ, hψ, step, side, arity, own, child]
  | all φ ih => simp [tokF, ih, step, side, arity, own, child]

/- The list consists of the symbols of a term with `b` bound variables in scope. -/
def wfT (b : ℕ) (u : List Tok) : Bool := decide (parse u = [(1, b)])

/- The list consists of the symbols of a formula with `b` bound variables in scope. -/
def wfF (b : ℕ) (u : List Tok) : Bool := decide (parse u = [(2, b)])

theorem wfT_iff {b : ℕ} {u : List Tok} :
    wfT b u = true ↔ ∃ t : RawLang.Term (ℕ ⊕ Fin b), tokT t = u := by
  rw [wfT, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨us, h1, rfl⟩ := exists_parse u
    rw [h] at h1
    cases h1 with
    | cons h2 h3 => cases h3; simpa using h2.1 rfl
  · rintro ⟨t, rfl⟩
    exact foldr_tokT t []

theorem wfF_iff {b : ℕ} {u : List Tok} :
    wfF b u = true ↔ ∃ φ : RawLang.BoundedFormula ℕ b, tokF φ = u := by
  rw [wfF, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨us, h1, rfl⟩ := exists_parse u
    rw [h] at h1
    cases h1 with
    | cons h2 h3 => cases h3; simpa using h2.2 rfl
  · rintro ⟨φ, rfl⟩
    exact foldr_tokF φ []

/-! ### Instantiation and free variables -/

/- The same symbol with `b` bound variables in scope. -/
def setDepth (b : ℕ) (t : Tok) : Tok := (t.1, t.2.1, t.2.2.1, b)

/- The symbols that replace the symbol `t` of a formula when its outermost bound variable is
replaced by the term with no bound variables whose symbols are `u`; this term may have free
variables. -/
def inst (u : List Tok) (t : Tok) : List Tok :=
  if t.1 = 2 ∧ t.2.1 + 1 = t.2.2.2 then u.map (setDepth (t.2.2.2 - 1))
  else [setDepth (t.2.2.2 - 1) t]

private theorem tokT_relabel_inl (t : RawLang.Term ℕ) (m : ℕ) :
    tokT (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin m)) =
      (tokT (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))).map (setDepth m) := by
  induction t with
  | var x => rfl
  | func f ts ih => simp only [Term.relabel, tokT, List.map_cons, List.map_flatMap, ih]; rfl

private theorem tokT_instantiateTerm (t : RawLang.Term ℕ) {m : ℕ}
    (s : RawLang.Term (ℕ ⊕ Fin (m + 1))) :
    tokT (FOL.instantiateTerm t s) =
      (tokT s).flatMap (inst (tokT (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))) := by
  induction s with
  | var x =>
    rcases x with x | i
    · simp [tokT, inst, setDepth]
    · refine Fin.cases ?_ (fun i => ?_) i
      · rw [FOL.instantiateTerm_var_zero, tokT_relabel_inl]
        simp [tokT, inst]
      · have h : m + 1 - 1 - (i.succ : ℕ) = m - 1 - i := by simp; omega
        have h' : ¬ m - 1 - (i : ℕ) = m := by have := i.is_lt; omega
        rw [FOL.instantiateTerm_var_succ]
        simp only [tokT, h]
        simp [inst, setDepth, h']
  | func f ts ih =>
    rw [FOL.instantiateTerm_func]
    simp only [tokT, List.flatMap_cons, List.flatMap_assoc, ih]
    simp [inst, setDepth]

theorem tokF_instantiate (t : RawLang.Term ℕ) {m : ℕ} (φ : RawLang.BoundedFormula ℕ (m + 1)) :
    tokF (FOL.instantiate t φ) =
      (tokF φ).flatMap (inst (tokT (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))) := by
  match m, φ with
  | _, .falsum => simp [tokF, inst, setDepth]
  | _, .equal s₁ s₂ =>
    rw [FOL.instantiate_equal]
    simp only [tokF, List.flatMap_cons, List.flatMap_append, tokT_instantiateTerm]
    simp [inst, setDepth]
  | _, .rel r ts =>
    rw [FOL.instantiate_rel]
    simp only [tokF, List.flatMap_cons, List.flatMap_assoc, tokT_instantiateTerm]
    simp [inst, setDepth]
  | _, .imp φ ψ =>
    rw [FOL.instantiate_imp]
    simp only [tokF, List.flatMap_cons, List.flatMap_append, tokF_instantiate t φ,
      tokF_instantiate t ψ]
    simp [inst, setDepth]
  | _, .all φ =>
    rw [FOL.instantiate_all]
    simp only [tokF, List.flatMap_cons, tokF_instantiate t φ]
    simp [inst, setDepth]

/- The variable `x` does not occur in the list of symbols. -/
def fresh (x : ℕ) (u : List Tok) : Bool := u.all fun t => !decide (t.1 = 1 ∧ t.2.1 = x)

private theorem notMem_tokT_iff (x : ℕ) {n : ℕ} (t : RawLang.Term (ℕ ⊕ Fin n)) :
    (∀ y ∈ tokT t, ¬ (y.1 = 1 ∧ y.2.1 = x)) ↔ x ∉ t.varFinsetLeft := by
  induction t with
  | var y =>
    rcases y with y | i
    · simp [tokT, Term.varFinsetLeft, eq_comm]
    · simp [tokT, Term.varFinsetLeft]
  | func f ts ih =>
    rw [tokT, List.forall_mem_cons, List.forall_mem_flatMap]
    simp only [ih]
    simp [Term.varFinsetLeft]

theorem fresh_tokF (x : ℕ) {n : ℕ} (φ : RawLang.BoundedFormula ℕ n) :
    fresh x (tokF φ) = true ↔ x ∉ φ.freeVarFinset := by
  suffices h : (∀ y ∈ tokF φ, ¬ (y.1 = 1 ∧ y.2.1 = x)) ↔ x ∉ φ.freeVarFinset by
    rw [← h, fresh, List.all_eq_true]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  induction φ with
  | falsum => simp [tokF, BoundedFormula.freeVarFinset]
  | equal s t =>
    rw [tokF, List.forall_mem_cons, List.forall_mem_append, notMem_tokT_iff, notMem_tokT_iff]
    simp [BoundedFormula.freeVarFinset]
  | rel r ts =>
    rw [tokF, List.forall_mem_cons, List.forall_mem_flatMap]
    simp only [notMem_tokT_iff]
    simp [BoundedFormula.freeVarFinset]
  | imp φ ψ hφ hψ =>
    rw [tokF, List.forall_mem_cons, List.forall_mem_append, hφ, hψ]
    simp [BoundedFormula.freeVarFinset]
  | all φ ih =>
    rw [tokF, List.forall_mem_cons, ih]
    simp [BoundedFormula.freeVarFinset]

/-! ### Formulas of the language of Presburger arithmetic -/

/- The symbol comes from `FRLang`, whose function symbols have the codes `z`, `o` and `a`. -/
def frTok (z o a : ℕ) (t : Tok) : Bool :=
  decide (t.1 = 2) || (decide (t.1 = 3) && ((decide (t.2.1 = 0) &&
    (decide (t.2.2.1 = z) || decide (t.2.2.1 = o))) || (decide (t.2.1 = 2) &&
      decide (t.2.2.1 = a)))) || decide (t.1 = 4) || decide (t.1 = 5) || decide (t.1 = 7) ||
        decide (t.1 = 8)

/- The part of the binary code of a formula of `FRLang` that comes from a symbol, where `z` is the
code of `0` and not that of `1`. -/
def frBits (z : ℕ) (t : Tok) : List Bool :=
  if t.1 = 2 then [false, false] ++ encNat t.2.1
  else if t.1 = 3 then
    if t.2.1 = 0 then if t.2.2.1 = z then [true, false, false] else [true, false, true]
    else [true, true]
  else if t.1 = 4 then [false, false]
  else if t.1 = 5 then [false, true]
  else if t.1 = 7 then [true, false]
  else [true, true]

variable (κ : FRLang →ᴸ RawLang)

/- The code of the symbol `0`. -/
abbrev zCode : ℕ := κ.onFunction FRFunc.zero

/- The code of the symbol `1`. -/
abbrev oCode : ℕ := κ.onFunction FRFunc.one

/- The code of the symbol `+`. -/
abbrev aCode : ℕ := κ.onFunction FRFunc.add

/- The image of a formula of `FRLang` as a formula with free variables in `ℕ`. -/
def img {n : ℕ} (φ : FRLang.BoundedFormula Empty n) : RawLang.BoundedFormula ℕ n :=
  FOL.rename (Empty.elim : Empty → ℕ) (κ.onBoundedFormula φ)

private def imgT {n : ℕ} (t : FRLang.Term (Empty ⊕ Fin n)) : RawLang.Term (ℕ ⊕ Fin n) :=
  FOL.renameTerm (Empty.elim : Empty → ℕ) (κ.onTerm t)

variable {κ}

private theorem tokT_imgT (h : oCode κ ≠ zCode κ) {n : ℕ} (t : FRLang.Term (Empty ⊕ Fin n)) :
    (∀ x ∈ tokT (imgT κ t), frTok (zCode κ) (oCode κ) (aCode κ) x = true) ∧
      (tokT (imgT κ t)).flatMap (frBits (zCode κ)) = encTerm t := by
  induction t with
  | var x =>
    rcases x with x | i
    · exact x.elim
    · constructor
      · simp [imgT, LHom.onTerm, FOL.renameTerm, tokT, frTok]
      · simp [imgT, LHom.onTerm, FOL.renameTerm, tokT, frBits, encTerm]
  | func f ts ih =>
    cases f with
    | zero =>
      constructor <;> simp [imgT, LHom.onTerm, FOL.renameTerm, tokT, frTok, frBits, encTerm]
    | one =>
      constructor <;> simp [imgT, LHom.onTerm, FOL.renameTerm, tokT, frTok, frBits, encTerm, h]
    | add =>
      have h0 := ih 0
      have h1 := ih 1
      have e : tokT (imgT κ (.func FRFunc.add ts)) =
          (3, 2, aCode κ, n) :: (tokT (imgT κ (ts 0)) ++ tokT (imgT κ (ts 1))) := by
        simp [imgT, LHom.onTerm, FOL.renameTerm, tokT, List.finRange_succ]
      rw [e, List.forall_mem_cons, List.forall_mem_append]
      exact ⟨⟨by simp [frTok], h0.1, h1.1⟩, by simp [h0.2, h1.2, frBits, encTerm]⟩

/- If `0` and `1` have distinct codes, then the symbols of the image of a formula of `FRLang` come
from `FRLang` and give its code. -/
theorem tokF_img (h : oCode κ ≠ zCode κ) {n : ℕ} (φ : FRLang.BoundedFormula Empty n) :
    (∀ x ∈ tokF (img κ φ), frTok (zCode κ) (oCode κ) (aCode κ) x = true) ∧
      (tokF (img κ φ)).flatMap (frBits (zCode κ)) = encFormula φ := by
  induction φ with
  | falsum => constructor <;> simp [img, LHom.onBoundedFormula, tokF, frTok, frBits, encFormula]
  | @equal n s t =>
    have h0 := tokT_imgT h s
    have h1 := tokT_imgT h t
    have e : tokF (img κ (.equal s t)) =
      (5, 0, 0, n) :: (tokT (imgT κ s) ++ tokT (imgT κ t)) := rfl
    rw [e, List.forall_mem_cons, List.forall_mem_append]
    exact ⟨⟨by simp [frTok], h0.1, h1.1⟩, by simp [h0.2, h1.2, frBits, encFormula]⟩
  | rel r ts => exact nomatch r
  | @imp n φ ψ h0 h1 =>
    have e : tokF (img κ (.imp φ ψ)) = (7, 0, 0, n) :: (tokF (img κ φ) ++ tokF (img κ ψ)) := rfl
    rw [e, List.forall_mem_cons, List.forall_mem_append]
    exact ⟨⟨by simp [frTok], h0.1, h1.1⟩, by simp [h0.2, h1.2, frBits, encFormula]⟩
  | @all n φ h0 =>
    have e : tokF (img κ (.all φ)) = (8, 0, 0, n) :: tokF (img κ φ) := rfl
    rw [e, List.forall_mem_cons]
    exact ⟨⟨by simp [frTok], h0.1⟩, by simp [h0.2, frBits, encFormula]⟩

private theorem exists_imgT {n : ℕ} (s : RawLang.Term (ℕ ⊕ Fin n))
    (h : ∀ x ∈ tokT s, frTok (zCode κ) (oCode κ) (aCode κ) x = true) : ∃ t, s = imgT κ t := by
  induction s with
  | var x =>
    rcases x with x | i
    · simp [tokT, frTok] at h
    · exact ⟨.var (.inr i), rfl⟩
  | @func k c ts ih =>
    have h1 := h (3, k, c, n) (by simp [tokT])
    have h2 := fun i => ih i fun x hx => h x (by
      simp only [tokT, List.mem_cons, List.mem_flatMap]
      exact .inr ⟨i, List.mem_finRange i, hx⟩)
    have h3 : (k = 0 ∧ (c = zCode κ ∨ c = oCode κ)) ∨ (k = 2 ∧ c = aCode κ) := by
      simpa [frTok] using h1
    rcases h3 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.func FRFunc.zero Fin.elim0, congrArg _ (Subsingleton.elim _ _)⟩
    · exact ⟨.func FRFunc.one Fin.elim0, congrArg _ (Subsingleton.elim _ _)⟩
    · choose t ht using h2
      exact ⟨.func FRFunc.add t, congrArg _ (funext ht)⟩

/- A formula whose symbols come from `FRLang` is the image of a formula of `FRLang`. -/
theorem exists_img {n : ℕ} (ψ : RawLang.BoundedFormula ℕ n)
    (h : ∀ x ∈ tokF ψ, frTok (zCode κ) (oCode κ) (aCode κ) x = true) : ∃ φ, ψ = img κ φ := by
  induction ψ with
  | falsum => exact ⟨.falsum, rfl⟩
  | equal s t =>
    obtain ⟨s, rfl⟩ := exists_imgT s fun x hx => h x (by simp [tokF, hx])
    obtain ⟨t, rfl⟩ := exists_imgT t fun x hx => h x (by simp [tokF, hx])
    exact ⟨.equal s t, rfl⟩
  | @rel n k r ts =>
    have := h (6, k, r, n) (by simp [tokF])
    simp [frTok] at this
  | imp φ ψ hφ hψ =>
    obtain ⟨φ, rfl⟩ := hφ fun x hx => h x (by simp [tokF, hx])
    obtain ⟨ψ, rfl⟩ := hψ fun x hx => h x (by simp [tokF, hx])
    exact ⟨.imp φ ψ, rfl⟩
  | all φ ih =>
    obtain ⟨φ, rfl⟩ := ih fun x hx => h x (by simp [tokF, hx])
    exact ⟨.all φ, rfl⟩

end Cslib.Logic.PresburgerProofLength.Internal
