/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.NMatrixFunctions

/-!
# The three-valued paraconsistent logics Pac, LP, J3 and LFI1

The truth values `0`, `½`, `1` are the elements `0`, `1`, `2` of `Fin 3`, in this order, and the
last two are designated. Each logic is the consequence relation `NMatrix.Entails` of a
deterministic matrix on these values:

* `pac` has negation, conjunction, disjunction and implication;
* `lp` is its implication-free fragment;
* `j3` adds a strong negation, `j3Falsum` a falsum constant, and `lfi1` a consistency connective.

The file proves that the three extensions of `pac` are conservative and define the same functions
of the variables.

## References

* [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
  (not read; unverified)
-/

@[expose] public section

namespace Cslib.Logic

namespace ThreeValuedParaconsistent

open NMatrix

/-! ### Signatures, truth tables and matrices -/

/-- The connectives of LP: negation, conjunction and disjunction. -/
inductive LPSymbol : ℕ → Type
  /-- Negation. -/
  | neg : LPSymbol 1
  /-- Conjunction. -/
  | conj : LPSymbol 2
  /-- Disjunction. -/
  | disj : LPSymbol 2

/-- The connectives of Pac: negation, conjunction, disjunction and implication. -/
inductive PacSymbol : ℕ → Type
  /-- Negation. -/
  | neg : PacSymbol 1
  /-- Conjunction. -/
  | conj : PacSymbol 2
  /-- Disjunction. -/
  | disj : PacSymbol 2
  /-- Implication. -/
  | imp : PacSymbol 2

/-- The inclusion of the connectives of LP in those of Pac. -/
def LPSymbol.toPac : ∀ {n : ℕ}, LPSymbol n → PacSymbol n
  | _, .neg => .neg
  | _, .conj => .conj
  | _, .disj => .disj

/-- The signature of `j3`: the connectives of Pac and a strong negation. -/
inductive J3Symbol : ℕ → Type
  /-- A connective of Pac. -/
  | pac {n : ℕ} (s : PacSymbol n) : J3Symbol n
  /-- Strong negation. -/
  | strongNeg : J3Symbol 1

/-- The signature of `j3Falsum`: the connectives of Pac and a falsum constant. -/
inductive J3FalsumSymbol : ℕ → Type
  /-- A connective of Pac. -/
  | pac {n : ℕ} (s : PacSymbol n) : J3FalsumSymbol n
  /-- Falsum. -/
  | falsum : J3FalsumSymbol 0

/-- The signature of `lfi1`: the connectives of Pac and a unary consistency connective. -/
inductive LFI1Symbol : ℕ → Type
  /-- A connective of Pac. -/
  | pac {n : ℕ} (s : PacSymbol n) : LFI1Symbol n
  /-- Consistency. -/
  | circ : LFI1Symbol 1

/-- The truth tables of Pac on `Fin 3`, whose elements `0`, `1`, `2` stand for `0`, `½`, `1`.
Negation reverses the order, so it fixes `½`; conjunction and disjunction are minimum and maximum;
`a → b` has the value of `b` if `a` is designated, and the value `1` if `a` has the value `0`. -/
def pacTable : ∀ {n : ℕ}, PacSymbol n → (Fin n → Fin 3) → Fin 3
  | _, .neg, x => (x 0).rev
  | _, .conj, x => min (x 0) (x 1)
  | _, .disj, x => max (x 0) (x 1)
  | _, .imp, x => if x 0 = 0 then 2 else x 1

/-- The truth tables of `j3`: those of Pac, with a strong negation of value `1` at `0` and value
`0` at `½` and `1`. -/
def j3Table : ∀ {n : ℕ}, J3Symbol n → (Fin n → Fin 3) → Fin 3
  | _, .pac s, x => pacTable s x
  | _, .strongNeg, x => if x 0 = 0 then 2 else 0

/-- The truth tables of `j3Falsum`: those of Pac, with a falsum constant of value `0`. -/
def j3FalsumTable : ∀ {n : ℕ}, J3FalsumSymbol n → (Fin n → Fin 3) → Fin 3
  | _, .pac s, x => pacTable s x
  | _, .falsum, _ => 0

/-- The truth tables of `lfi1`: those of Pac, with a consistency connective of value `0` at `½`
and value `1` at `0` and `1`. -/
def lfi1Table : ∀ {n : ℕ}, LFI1Symbol n → (Fin n → Fin 3) → Fin 3
  | _, .pac s, x => pacTable s x
  | _, .circ, x => if x 0 = 1 then 0 else 2

/-- The three-valued paraconsistent logic **Pac**, as a deterministic logical matrix. Its truth
values `0`, `½`, `1` are the elements `0`, `1`, `2` of `Fin 3`, and `½` and `1` are designated.
A valuation `v` satisfies

* `v (a ∧ b) = min (v a) (v b)` and `v (a ∨ b) = max (v a) (v b)`;
* `v (¬a) = 1 - v a`, so that `¬½ = ½`;
* `v (a → b) = v b` if `v a` is designated, and `v (a → b) = 1` if `v a = 0`.

A formula `q` follows from a set `Γ` of formulas, `pac.Entails Γ q`, when every valuation that
gives each member of `Γ` a designated value gives `q` a designated value.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
(not read; unverified). -/
def pac : NMatrix PacSymbol (Fin 3) := ofFunctions {1, 2} pacTable

/-- Priest's logic of paradox **LP**: the matrix of the connectives `¬`, `∧`, `∨` of Pac, with the
same truth tables and designated values.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4, footnote
9)][carnielli2005taxonomy] (not read; unverified). -/
def lp : NMatrix LPSymbol (Fin 3) := ofFunctions {1, 2} fun {_} s => pacTable s.toPac

/-- The logic **J3** of D'Ottaviano and da Costa, presented as the matrix of Pac with a strong
negation `∼` added, where `∼1 = ∼½ = 0` and `∼0 = 1`.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
(not read; unverified). -/
def j3 : NMatrix J3Symbol (Fin 3) := ofFunctions {1, 2} j3Table

/-- The logic J3 presented as the matrix of Pac with a constant of value `0` added.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
(not read; unverified). -/
def j3Falsum : NMatrix J3FalsumSymbol (Fin 3) := ofFunctions {1, 2} j3FalsumTable

/-- The logic **LFI1**: the matrix of Pac with a consistency connective `∘` added, where
`∘1 = ∘0 = 1` and `∘½ = 0`.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
(not read; unverified). -/
def lfi1 : NMatrix LFI1Symbol (Fin 3) := ofFunctions {1, 2} lfi1Table

/-- The classical truth tables of the connectives of Pac. -/
def classicalTable : ∀ {n : ℕ}, PacSymbol n → (Fin n → Bool) → Bool
  | _, .neg, x => !x 0
  | _, .conj, x => x 0 && x 1
  | _, .disj, x => x 0 || x 1
  | _, .imp, x => !x 0 || x 1

/-- Classical two-valued logic on the connectives of Pac, as a deterministic matrix on `Bool` with
designated value `true`. -/
def classical : NMatrix PacSymbol Bool := ofFunctions {true} classicalTable

/-! ### Fragments and conservative extensions -/

variable {α : Type*}

/-- LP is a fragment of Pac: on formulas without implication, the two logics have the same
consequences. -/
theorem pac_entails_rename_lp_iff {Γ : Set (Formula LPSymbol α)} {q : Formula LPSymbol α} :
    pac.Entails (rename LPSymbol.toPac '' Γ) (rename LPSymbol.toPac q) ↔ lp.Entails Γ q :=
  ofFunctions_entails_rename_iff _ _

/-- J3, presented with a strong negation, is a conservative extension of Pac: on formulas of Pac,
the two logics have the same consequences.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
(not read; unverified). -/
theorem j3_entails_rename_pac_iff {Γ : Set (Formula PacSymbol α)} {q : Formula PacSymbol α} :
    j3.Entails (rename J3Symbol.pac '' Γ) (rename J3Symbol.pac q) ↔ pac.Entails Γ q :=
  ofFunctions_entails_rename_iff _ _

/-- J3, presented with a falsum constant, is a conservative extension of Pac: on formulas of Pac,
the two logics have the same consequences.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
(not read; unverified). -/
theorem j3Falsum_entails_rename_pac_iff {Γ : Set (Formula PacSymbol α)}
    {q : Formula PacSymbol α} :
    j3Falsum.Entails (rename J3FalsumSymbol.pac '' Γ) (rename J3FalsumSymbol.pac q) ↔
      pac.Entails Γ q :=
  ofFunctions_entails_rename_iff _ _

/-- LFI1 is a conservative extension of Pac: on formulas of Pac, the two logics have the same
consequences.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
(not read; unverified). -/
theorem lfi1_entails_rename_pac_iff {Γ : Set (Formula PacSymbol α)} {q : Formula PacSymbol α} :
    lfi1.Entails (rename LFI1Symbol.pac '' Γ) (rename LFI1Symbol.pac q) ↔ pac.Entails Γ q :=
  ofFunctions_entails_rename_iff _ _

/-! ### The three presentations of J3 -/

private theorem exists_eval_eq {S T : ℕ → Type} {opS : ∀ {n : ℕ}, S n → (Fin n → Fin 3) → Fin 3}
    {opT : ∀ {n : ℕ}, T n → (Fin n → Fin 3) → Fin 3}
    (h : ∀ {n : ℕ} (s : S n) (ts : Fin n → Formula T α), ∃ t : Formula T α,
      ∀ x : α → Fin 3, eval opT x t = opS s fun i => eval opT x (ts i))
    (t : Formula S α) : ∃ t' : Formula T α, ∀ x : α → Fin 3, eval opT x t' = eval opS x t := by
  induction t with
  | var i => exact ⟨.var i, fun _ => rfl⟩
  | func s xs ih =>
    choose ts hts using ih
    obtain ⟨t, ht⟩ := h s ts
    exact ⟨t, fun x => (ht x).trans (congrArg (opS s) (funext fun i => hts i x))⟩

private theorem exists_strongNeg (ts : Fin 1 → Formula J3FalsumSymbol α) :
    ∃ t : Formula J3FalsumSymbol α, ∀ x : α → Fin 3, eval j3FalsumTable x t =
      j3Table .strongNeg fun i => eval j3FalsumTable x (ts i) :=
  ⟨.func (.pac .imp) ![ts 0, .func .falsum ![] ], fun _ => rfl⟩

private theorem exists_falsum [Nonempty α] (ts : Fin 0 → Formula LFI1Symbol α) :
    ∃ t : Formula LFI1Symbol α, ∀ x : α → Fin 3, eval lfi1Table x t =
      j3FalsumTable .falsum fun i => eval lfi1Table x (ts i) := by
  let p : Formula LFI1Symbol α := .var (Classical.arbitrary α)
  refine ⟨.func (.pac .conj) ![.func .circ ![p], .func (.pac .conj)
    ![p, .func (.pac .neg) ![p] ] ], fun x => ?_⟩
  change min (if x _ = 1 then (0 : Fin 3) else 2) (min (x _) (x _).rev) = 0
  generalize x (Classical.arbitrary α) = a
  revert a
  decide

private theorem exists_circ (ts : Fin 1 → Formula J3Symbol α) :
    ∃ t : Formula J3Symbol α, ∀ x : α → Fin 3, eval j3Table x t =
      lfi1Table .circ fun i => eval j3Table x (ts i) := by
  refine ⟨.func .strongNeg ![.func (.pac .conj) ![ts 0, .func (.pac .neg) ![ts 0] ] ], fun x => ?_⟩
  change (if min (eval j3Table x (ts 0)) (eval j3Table x (ts 0)).rev = 0 then (2 : Fin 3) else 0) =
    if eval j3Table x (ts 0) = 1 then 0 else 2
  generalize eval j3Table x (ts 0) = a
  revert a
  decide

private theorem range_subset_of_exists {S T : ℕ → Type}
    {opS : ∀ {n : ℕ}, S n → (Fin n → Fin 3) → Fin 3}
    {opT : ∀ {n : ℕ}, T n → (Fin n → Fin 3) → Fin 3}
    (h : ∀ t : Formula S α, ∃ t' : Formula T α, ∀ x : α → Fin 3, eval opT x t' = eval opS x t) :
    Set.range (fun (t : Formula S α) (x : α → Fin 3) => eval opS x t) ⊆
      Set.range (fun (t : Formula T α) (x : α → Fin 3) => eval opT x t) := by
  rintro _ ⟨t, rfl⟩
  obtain ⟨t', ht'⟩ := h t
  exact ⟨t', funext ht'⟩

/-- The strong negation `∼`, the falsum constant and the consistency connective `∘` present the
same logic: over any nonempty type of variables, the formulas of `j3`, of `j3Falsum` and of `lfi1`
define the same functions from the values of the variables to `{0, ½, 1}`. All three have the same
designated values.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
(not read; unverified). -/
theorem range_eval_j3_eq [Nonempty α] :
    Set.range (fun (t : Formula J3Symbol α) (x : α → Fin 3) => eval j3Table x t) =
        Set.range (fun (t : Formula J3FalsumSymbol α) (x : α → Fin 3) => eval j3FalsumTable x t) ∧
      Set.range (fun (t : Formula J3Symbol α) (x : α → Fin 3) => eval j3Table x t) =
        Set.range (fun (t : Formula LFI1Symbol α) (x : α → Fin 3) => eval lfi1Table x t) := by
  have h₁ (t : Formula J3Symbol α) : ∃ t' : Formula J3FalsumSymbol α, ∀ x : α → Fin 3,
      eval j3FalsumTable x t' = eval j3Table x t := by
    refine exists_eval_eq (fun s ts => ?_) t
    cases s with
    | pac s => exact ⟨.func (.pac s) ts, fun _ => rfl⟩
    | strongNeg => exact exists_strongNeg ts
  have h₂ (t : Formula J3FalsumSymbol α) : ∃ t' : Formula LFI1Symbol α, ∀ x : α → Fin 3,
      eval lfi1Table x t' = eval j3FalsumTable x t := by
    refine exists_eval_eq (fun s ts => ?_) t
    cases s with
    | pac s => exact ⟨.func (.pac s) ts, fun _ => rfl⟩
    | falsum => exact exists_falsum ts
  have h₃ (t : Formula LFI1Symbol α) : ∃ t' : Formula J3Symbol α, ∀ x : α → Fin 3,
      eval j3Table x t' = eval lfi1Table x t := by
    refine exists_eval_eq (fun s ts => ?_) t
    cases s with
    | pac s => exact ⟨.func (.pac s) ts, fun _ => rfl⟩
    | circ => exact exists_circ ts
  have r₁ := range_subset_of_exists h₁
  have r₂ := range_subset_of_exists h₂
  have r₃ := range_subset_of_exists h₃
  exact ⟨r₁.antisymm (r₂.trans r₃), (r₁.trans r₂).antisymm r₃⟩

end ThreeValuedParaconsistent
end Cslib.Logic
