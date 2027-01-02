/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Logics.Modal.Quantified

/-!
# The two-variable language with a single monadic predicate letter

The formulas of this language are built from the atomic formulas `P(x)` and `P(y)` with `∧`, `¬`,
`□`, `∀ x` and `∀ y`. A set of formulas of the quantified modal language is undecidable in the
two-variable language when no machine decides which formulas of the two-variable language belong
to it.

## Main definition

* `MonadicTwoVariableUndecidable`: undecidability in the two-variable language.

## Supporting declarations

These are in the namespace `Internal`.

* `MonadicTwoVariableFormula`: the formulas of the two-variable language.
* `MonadicTwoVariableFormula.toFormula`: their translation into the quantified modal language.
* `MonadicTwoVariableFormula.code`, `MonadicTwoVariableFormula.ofCode`: the coding of the formulas
  by natural numbers and its inverse.
* `MonadicTwoVariableFormula.primrec_constructors`: the coding is computable.

## Implementation notes

The formulas have named variables, so a quantifier may bind a variable that is already bound,
while the bound variables of `Formula` have no names. Different formulas have different codes, but
formulas that differ only in the names of their bound variables have the same translation. In
`Formula` the letter `P` is the monadic letter `0`, and `x` and `y` are the free variables `0` and
`1`. A set of formulas is a family of sets, one for each number of free variables, and a formula of
the two-variable language is read as a formula in two free variables. The abbreviations
`Formula.disj`, `Formula.imp`, `Formula.ex` and `Formula.dia` of the quantified modal language use
only negation, conjunction, `∀` and `□`, so `∨`, `→`, `∃` and `◇` add no formula to the language.
No undecidability result is proved here.

## Reference

* M. Rybakov and D. Shkatov, *Undecidability of first-order modal and intuitionistic logics with
  two variables and one monadic predicate letter*, Studia Logica 107 (2019), 695–717,
  [arXiv:1706.05060v5](https://arxiv.org/abs/1706.05060v5), abstract, §2.1 and Theorems 2.6
  and 2.11.
-/

@[expose] public section

namespace Cslib.Modal.Quantified

namespace Internal

/- The formulas of the two-variable language with a single monadic predicate letter `P`. They are
built from the atomic formulas `P(x)` and `P(y)` with `∧`, `¬`, `□`, `∀ x` and `∀ y`, and have no
other predicate letter and no constants, function symbols, equality or falsity. The variables `x`
and `y` are `0` and `1`. -/
inductive MonadicTwoVariableFormula where
  | atom (v : Fin 2)
  | conj (φ ψ : MonadicTwoVariableFormula)
  | neg (φ : MonadicTwoVariableFormula)
  | box (φ : MonadicTwoVariableFormula)
  | all (v : Fin 2) (φ : MonadicTwoVariableFormula)

namespace MonadicTwoVariableFormula

/- The translation of a formula into the quantified modal language, along a map `ρ` that takes `x`
and `y` to two of the `n` free variables, which may be equal. It reads `P` as the monadic letter `0`
and keeps `∧`, `¬` and `□`. A quantifier `∀ v` becomes a quantifier over a new variable, which
replaces the occurrences of `v` that are free in the body. -/
def toFormula : {n : ℕ} → (Fin 2 → Fin n) → MonadicTwoVariableFormula → Formula n
  | _, ρ, atom v => .atom (arity := 1) 0 fun _ => ρ v
  | _, ρ, conj φ ψ => .conj (toFormula ρ φ) (toFormula ρ ψ)
  | _, ρ, neg φ => .neg (toFormula ρ φ)
  | _, ρ, box φ => .box (toFormula ρ φ)
  | _, ρ, all v φ => .all (toFormula (Function.update (Fin.succ ∘ ρ) v 0) φ)

/- The code of a formula. The codes of `P(x)` and `P(y)` are `0` and `1`. If `φ` and `ψ` have codes
`a` and `b`, then `φ ∧ ψ` has code `5 * Nat.pair a b + 2`, and `¬ φ`, `□ φ`, `∀ x, φ` and `∀ y, φ`
have codes `5 * a + 3`, `5 * a + 4`, `5 * a + 5` and `5 * a + 6`. This coding is introduced here. -/
def code : MonadicTwoVariableFormula → ℕ
  | atom v => v
  | conj φ ψ => 5 * Nat.pair φ.code ψ.code + 2
  | neg φ => 5 * φ.code + 3
  | box φ => 5 * φ.code + 4
  | all v φ => 5 * φ.code + 5 + v

private theorem lt_add_two {a n : ℕ} (h : a ≤ n / 5) : a < n + 2 := by omega

/- The formula that a natural number codes. This is the inverse of `code`. -/
def ofCode : ℕ → MonadicTwoVariableFormula
  | 0 => atom 0
  | 1 => atom 1
  | n + 2 =>
    match n % 5 with
    | 0 => conj (ofCode (n / 5).unpair.1) (ofCode (n / 5).unpair.2)
    | 1 => neg (ofCode (n / 5))
    | 2 => box (ofCode (n / 5))
    | 3 => all 0 (ofCode (n / 5))
    | _ => all 1 (ofCode (n / 5))
termination_by n => n
decreasing_by
  all_goals
    first
    | exact lt_add_two le_rfl
    | exact lt_add_two (Nat.unpair_left_le _)
    | exact lt_add_two (Nat.unpair_right_le _)

private theorem ofCode_add_two (m r : ℕ) (hr : r < 5) :
    ofCode (5 * m + r + 2) =
      match (generalizing := false) r with
      | 0 => conj (ofCode m.unpair.1) (ofCode m.unpair.2)
      | 1 => neg (ofCode m)
      | 2 => box (ofCode m)
      | 3 => all 0 (ofCode m)
      | _ => all 1 (ofCode m) := by
  have hm : (5 * m + r) % 5 = r := by omega
  have hd : (5 * m + r) / 5 = m := by omega
  rw [ofCode, hm, hd]

private theorem ofCode_code (φ : MonadicTwoVariableFormula) : ofCode φ.code = φ := by
  induction φ with
  | atom v => match v with | 0 | 1 => simp [code, ofCode]
  | conj φ ψ hφ hψ => exact (ofCode_add_two _ 0 (by decide)).trans (by simp [hφ, hψ])
  | neg φ hφ => exact (ofCode_add_two _ 1 (by decide)).trans (by simp [hφ])
  | box φ hφ => exact (ofCode_add_two _ 2 (by decide)).trans (by simp [hφ])
  | all v φ hφ =>
    match v with
    | 0 => exact (ofCode_add_two _ 3 (by decide)).trans (by simp [hφ])
    | 1 => exact (ofCode_add_two _ 4 (by decide)).trans (by simp [hφ])

private theorem code_ofCode (n : ℕ) : (ofCode n).code = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 => simp [ofCode, code]
    | n + 2 =>
      obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 5 ∧ n = 5 * m + r :=
        ⟨n / 5, n % 5, Nat.mod_lt _ (by decide), (Nat.div_add_mod n 5).symm⟩
      have h₁ := Nat.unpair_left_le m
      have h₂ := Nat.unpair_right_le m
      rw [ofCode_add_two m r hr]
      match r, hr with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
        simp [code, ih m (by omega), ih m.unpair.1 (by omega), ih m.unpair.2 (by omega)]

/- Taking a formula to its code is a bijection onto the natural numbers. Machines read the formulas
through this coding. -/
instance instDenumerable : Denumerable MonadicTwoVariableFormula :=
  Denumerable.mk' ⟨code, ofCode, by exact ofCode_code, by exact code_ofCode⟩

/- The coding is computable: each way to build a formula is primitive recursive when formulas are
given by their codes. -/
theorem primrec_constructors :
    Primrec atom ∧ Primrec₂ conj ∧ Primrec neg ∧ Primrec box ∧ Primrec₂ all := by
  have linear (r : ℕ) {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
      Primrec fun a => 5 * f a + r :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) hf) (Primrec.const r)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Primrec.encode_iff.1 (Primrec.encode.of_eq fun _ => rfl)
  · exact Primrec.encode_iff.1 ((linear 2 (Primrec₂.natPair.comp
      (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd))).of_eq fun _ => rfl)
  · exact Primrec.encode_iff.1 ((linear 3 Primrec.encode).of_eq fun _ => rfl)
  · exact Primrec.encode_iff.1 ((linear 4 Primrec.encode).of_eq fun _ => rfl)
  · exact Primrec.encode_iff.1 ((Primrec.nat_add.comp (linear 5 (Primrec.encode.comp Primrec.snd))
      (Primrec.encode.comp Primrec.fst)).of_eq fun _ => rfl)

end MonadicTwoVariableFormula

end Internal

/-- **The two-variable language with a single monadic predicate letter.** Fix two distinct
individual variables $x$ and $y$ and a monadic predicate letter $P$ of the quantified modal
language. The two-variable language with a single monadic predicate letter is the set of formulas
built from the atomic formulas $P(x)$ and $P(y)$ with $\wedge$, $\neg$, $\Box$, $\forall x$ and
$\forall y$, with $\vee$, $\to$, $\exists$ and $\Diamond$ defined as usual. It has no other
predicate letter, no constants, no function symbols and no equality. Its formulas are identified
with natural numbers through a computable coding. A set $L$ of formulas of the quantified modal
language is undecidable in this language when the set of formulas of the language that belong to $L$
is not decidable by a multi-stack Turing machine.

In Lean, $x$, $y$ and $P$ are the variables $x_0$ and $x_1$ and the monadic letter of index $0$. The
set $L$ consists, for each $n$, of formulas whose free variables are among $x_0, \dots, x_{n-1}$. A
formula of the two-variable language belongs to $L$ when its translation
(`Internal.MonadicTwoVariableFormula.toFormula`) into a formula whose free variables are among $x_0$
and $x_1$ belongs to $L$. The coding is `Internal.MonadicTwoVariableFormula.code`.

Source: M. Rybakov and D. Shkatov, *Undecidability of first-order modal and intuitionistic logics
with two variables and one monadic predicate letter*, Studia Logica 107 (2019), 695–717,
arXiv:1706.05060v5, abstract and §2.1, for the language; the coding is introduced here. -/
def MonadicTwoVariableUndecidable (L : {n : ℕ} → Formula n → Prop) : Prop :=
  ¬ Cslib.Decidability.TM2Decidable fun φ : Internal.MonadicTwoVariableFormula =>
    L (φ.toFormula id)

end Cslib.Modal.Quantified
