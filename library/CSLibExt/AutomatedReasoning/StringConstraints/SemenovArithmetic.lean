/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Data.Nat.BitEncodingLaws
import CSLibExt.Computability.Languages.Congruences.Minimality
import CSLibExt.Computability.Languages.ContextFree.NonClosure
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Generalised Semënov arithmetic

The ordinary language uses equations over natural numbers. The extension tests tuples of
numbers against regular languages read one column at a time. Negation takes an ordinary
formula, so no regular predicate can occur in its scope.

Source: ATLAS, *Generalised Semënov arithmetic*, in *String program constraints*,
statement from the binary encoding through the size conventions.
-/

@[expose] public section

open scoped Computability

namespace Cslib.AutomatedReasoning.StringConstraints.Semenov

variable {k n : ℕ} {r : Bool}

/-- One simultaneous binary digit on each of `k` tracks. -/
abbrev Letter (k : ℕ) := Fin k → Bool

/-- Decode each track from most to least significant bit. The empty input gives all zeros. -/
def value (w : List (Letter k)) (i : Fin k) : ℕ := Nat.ofBitsBE (w.map (· i))

/-- The tuples represented by at least one word of `L`. -/
def values (L : Language (Letter k)) : Set (Fin k → ℕ) := {v | ∃ w ∈ L, value w = v}

/-- Prefix a word of `L` with any number of common zero columns. -/
def pad (L : Language (Letter k)) : Language (Letter k) :=
  ({[fun _ => false]} : Language (Letter k))∗ * L

/-- A language is zero closed when padding leaves it unchanged. -/
def ZeroClosed (L : Language (Letter k)) : Prop := L = pad L

theorem pad_regular {L : Language (Letter k)} (h : L.IsRegular) : (pad L).IsRegular :=
  Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.kstar
    (Cslib.Language.IsRegular.char (fun _ => false))) h

/-- The padded language is zero closed, a corollary of `kstar_mul_kstar`. -/
theorem zeroClosed_pad (L : Language (Letter k)) : ZeroClosed (pad L) := by
  unfold ZeroClosed pad
  rw [← mul_assoc, kstar_mul_kstar]

/-- A leading zero column preserves the tuple, a corollary of `Nat.ofBitsBE_cons` on each track. -/
theorem value_cons_zero (w : List (Letter k)) : value ((fun _ => false) :: w) = value w := by
  funext i
  simp [value, Nat.ofBitsBE_cons]

/-- Padding can change the language, but never its relation on natural numbers. -/
theorem values_pad (L : Language (Letter k)) : values (pad L) = values L := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z, hz, u, hu, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨m, rfl⟩ := Cslib.Language.mem_kstar_singleton.mp hz
    refine ⟨u, hu, ?_⟩
    clear hw hz
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.cons_append, value_cons_zero, ih]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar _, u, hu, rfl⟩, rfl⟩

/-- A regular predicate of positive arity, specified by its language before padding. -/
structure RegularPredicate (k : ℕ) where
  pos : 0 < k
  language : Language (Letter k)
  regular : language.IsRegular

/-- The state count of the canonical DFA: one state per left quotient after padding. -/
noncomputable def RegularPredicate.states (P : RegularPredicate k) : ℕ :=
  Nat.card (Set.range (pad P.language).leftQuotient)

/-- A DFA for the padded language attains this count, and no smaller DFA recognizes it. -/
theorem RegularPredicate.isLeast_states (P : RegularPredicate k) :
    IsLeast {m : ℕ | ∃ M : DFA (Letter k) (Fin m), M.accepts = pad P.language} P.states := by
  let _ := (pad_regular P.regular).finite_range_leftQuotient.to_subtype
  unfold states
  refine ⟨⟨DFA.reindex (Finite.equivFin _) (pad P.language).toDFA, ?_⟩, ?_⟩
  · rw [DFA.accepts_reindex, Language.accepts_toDFA]
  · rintro m ⟨M, hM⟩
    simpa only [Nat.card_fin] using
      Cslib.Language.natCard_range_leftQuotient_le_natCard_state M hM

theorem RegularPredicate.states_pos (P : RegularPredicate k) : 0 < P.states := by
  obtain ⟨M, _⟩ := P.isLeast_states.1
  exact Fin.pos M.start

/-- The ordinary atoms in a context of `n` variables. A sum may repeat a variable. -/
inductive Equation (n : ℕ) where
  | linear (d : ℕ) (a : Fin d → ℤ) (x : Fin d → Fin n) (b : ℤ)
  | power (x y : Fin n)

/-- Linear equations use integer arithmetic on natural inputs. The power atom relates the
output `x` to the exponent `y`, without introducing a function symbol. -/
def Equation.Holds (v : Fin n → ℕ) : Equation n → Prop
  | .linear _ a x b => (∑ i, a i * (v (x i) : ℤ)) = b
  | .power x y => v x = 2 ^ v y

/-- `Formula false n` is ordinary syntax and `Formula true n` also permits regular atoms.
Negation always takes ordinary syntax. A binder introduces variable zero and shifts the
previous variables up by one. The argument map of a regular atom need not be injective. -/
inductive Formula : Bool → ℕ → Type where
  | atom {r : Bool} {n : ℕ} (e : Equation n) : Formula r n
  | reg {k n : ℕ} (P : RegularPredicate k) (x : Fin k → Fin n) : Formula true n
  | neg {r : Bool} {n : ℕ} (p : Formula false n) : Formula r n
  | conj {r : Bool} {n : ℕ} (p q : Formula r n) : Formula r n
  | disj {r : Bool} {n : ℕ} (p q : Formula r n) : Formula r n
  | ex {r : Bool} {n : ℕ} (p : Formula r (n + 1)) : Formula r n
  | all {r : Bool} {n : ℕ} (p : Formula r (n + 1)) : Formula r n

/-- Satisfaction over the naturals. A regular atom asks whether the selected tuple of values
has a simultaneous representation in the padded language. -/
def Formula.Holds : {r : Bool} → {n : ℕ} → Formula r n → (Fin n → ℕ) → Prop
  | _, _, .atom e, v => e.Holds v
  | _, _, .reg P x, v => (v ∘ x) ∈ values (pad P.language)
  | _, _, .neg p, v => ¬ p.Holds v
  | _, _, .conj p q, v => p.Holds v ∧ q.Holds v
  | _, _, .disj p q, v => p.Holds v ∨ q.Holds v
  | _, _, .ex p, v => ∃ a : ℕ, p.Holds (Fin.cons a v)
  | _, _, .all p, v => ∀ a : ℕ, p.Holds (Fin.cons a v)

/-- The relation on `n` natural numbers defined by a formula. -/
def Formula.satisfying (p : Formula r n) : Set (Fin n → ℕ) := {v | p.Holds v}

/-- Semënov arithmetic: the true sentences with linear and power equations only.
Linear equations include the constants via `x = 0` and `x = 1`, and ternary addition via
`x + y - z = 0`. -/
def ordinaryTheory : Set (Formula false 0) := {p | p.Holds Fin.elim0}

/-- **Generalised Semënov arithmetic.** The true first-order sentences over the naturals
with integer linear equations, the relation `x = 2^y`, and positive regular predicates of
every nonzero arity. Each predicate denotes the tuples decoded from its zero-padded language.

Source: ATLAS, *Generalised Semënov arithmetic*, statement on the ordinary and extended theories. -/
def theory : Set (Formula true 0) := {p | p.Holds Fin.elim0}

/-- The formula has no binders, even within the scope of a connective. -/
def Formula.IsQuantifierFree : {r : Bool} → {n : ℕ} → Formula r n → Prop
  | _, _, .atom .. | _, _, .reg .. => True
  | _, _, .neg p => p.IsQuantifierFree
  | _, _, .conj p q | _, _, .disj p q => p.IsQuantifierFree ∧ q.IsQuantifierFree
  | _, _, .ex .. | _, _, .all .. => False

/-- A possibly empty block of existential quantifiers followed by a quantifier-free matrix. -/
def Formula.IsExistential : {r : Bool} → {n : ℕ} → Formula r n → Prop
  | _, _, .ex p => p.IsExistential
  | _, _, p => p.IsQuantifierFree

/-- Count written symbols, not syntax nodes. Each variable, `+`, `=` and `^` costs one.
Write every coefficient next to its variable and separate summands by `+`. Write an empty
sum as `0`. Numerals use binary digits without leading zeros (one digit for zero), with a
minus sign precisely for negative numbers. In particular the power atom reads `x=10^y`. -/
def Equation.symbols (e : Equation n) : ℕ :=
  let numeral (z : ℤ) := max 1 z.natAbs.size + if z < 0 then 1 else 0
  match e with
  | .linear d a _ b =>
    (if d = 0 then 1 else (∑ i, (numeral (a i) + 1)) + (d - 1)) + 1 + numeral b
  | .power _ _ => 1 + 1 + numeral 2 + 1 + 1

/-- Sum the sizes of all atomic occurrences. In particular, on the existential fragment neither
connectives nor binders contribute, and a regular atom contributes just its minimal state count. -/
noncomputable def Formula.size : {r : Bool} → {n : ℕ} → Formula r n → ℕ
  | _, _, .atom e => e.symbols
  | _, _, .reg P _ => P.states
  | _, _, .conj p q | _, _, .disj p q => p.size + q.size
  | _, _, .neg p | _, _, .ex p | _, _, .all p => p.size

end Cslib.AutomatedReasoning.StringConstraints.Semenov
