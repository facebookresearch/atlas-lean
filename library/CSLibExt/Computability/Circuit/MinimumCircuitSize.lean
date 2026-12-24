/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.BigOperators

/-!
# Circuit complexity of a Boolean function and truth tables

Over CSLib's De Morgan basis (binary AND, binary OR, NOT and the two constants, every gate
counted), this module enumerates the assignments of `n` inputs in lexicographic order, lists truth
tables in that order, counts wire uses, and defines De Morgan formulas and their leaf size. It
constructs `circuitComplexity n`, which bundles the attained minimum gate counts of Boolean
functions of `n` inputs, on all inputs and on each set of inputs, with the truth-table bijection
and the formula predicate and leaf size, and it defines the Minimum Circuit Size Problem and its
gap version from those gate counts.

## Main definitions

* `lexInput`, `truthTable`: the `i`-th assignment in lexicographic order, and a truth table.
* `fanOut`, `IsFormula`, `leafSize`: wire uses, De Morgan formulas and their leaf size.
* `CircuitComplexitySpecification`: what a construction of circuit complexity on `n` inputs
  provides.
* `circuitComplexity`: that construction.
* `minimumCircuitSizeProblems`: MCSP, `MCSP[s]` and the promise problem `Gap-MCSP[s₁, s₂]`.

## Main results

* `lexInput_bijective`: the lexicographic enumeration of assignments is a bijection.

## Implementation notes

The gate counts are CSLib's circuit complexities `Cslib.Circuits.complexityOn` and
`Cslib.Circuits.complexity` of the one-output function `single f` under `Boolean.interpretation`.
CSLib proves the De Morgan basis complete with the Lupanov construction, so every Boolean function
has a circuit and the least gate count is attained, on all inputs and on every support. The
truth-table bijection sends `f` to `f ∘ lexInput n`. It is a bijection because `lexInput n` is
one: coordinate `j` of `lexInput n i` is bit `n - 1 - j` of `i`, and two numbers below `2 ^ n`
that agree in the bits `0, …, n - 1` are equal.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.CircuitComplexityWanted

open Cslib.Circuits

/-- The `i`-th assignment in lexicographic order, with coordinate zero varying slowest. -/
def lexInput (n : ℕ) (i : Fin (2 ^ n)) : Fin n → Bool :=
  fun j => decide ((i.val / 2 ^ (n - 1 - j.val)) % 2 = 1)

/-- The values of a Boolean function at the lexicographically ordered assignments. -/
def truthTable {n : ℕ} (f : (Fin n → Bool) → Bool) : Fin (2 ^ n) → Bool :=
  fun i => f (lexInput n i)

/-- Uses of a wire, counting every gate-argument occurrence and output designation. -/
def fanOut {n m : ℕ} (c : Circuit Boolean.signature n m) (w : Wire n c.size) : ℕ :=
  (Finset.univ.sum fun j : Fin c.size =>
    (Finset.univ.filter fun k : Fin (Boolean.signature.Arity (c.program.lines j).op) =>
      (c.program.lines j).wires k = w).card) +
  (Finset.univ.filter fun o : Fin m => c.outputs o = w).card

/-- Every operation gate has exactly one use, including the root's output designation. -/
def IsFormula {n : ℕ} (c : Circuit Boolean.signature n 1) : Prop :=
  ∀ j : Fin c.size, fanOut c (.gate j) = 1

/-- Input-leaf occurrences, including an output that directly selects an input.
Repeated occurrences of the same input variable count separately. -/
def leafSize {n : ℕ} (c : Circuit Boolean.signature n 1) : ℕ :=
  (Finset.univ.sum fun j : Fin c.size =>
    (Finset.univ.filter fun k : Fin (Boolean.signature.Arity (c.program.lines j).op) =>
      ∃ i : Fin n, (c.program.lines j).wires k = .input i).card) +
  (Finset.univ.filter fun o : Fin 1 => ∃ i : Fin n, c.outputs o = .input i).card

/-- **Circuit complexity specification.** A bundle, for `n` inputs, of two functions,
a correspondence and a formula predicate over single-output circuits in the De Morgan
signature `Boolean.signature` (binary AND, binary OR, NOT and the two constants) with
`Boolean.interpretation`. `complexityOn S f` is the gate count of some circuit that computes `f`
on the inputs in `S`, and no such circuit has fewer gates; `complexity f` is the same for
circuits computing `f` on all inputs. `truthTableEquiv` is a bijection from Boolean functions of
`n` inputs to strings of length `2 ^ n`, equal to `truthTable`. `formula c` holds exactly when
every operation gate of `c` has fan-out one (`IsFormula`), and `formulaLeafSize` of a formula
equals `leafSize`. -/
structure CircuitComplexitySpecification (n : ℕ) where
  /-- Circuit complexity on each support. -/
  complexityOn : Set (Fin n → Bool) → ((Fin n → Bool) → Bool) → ℕ
  /-- The minimum is attained, and bounds every agreeing circuit's gate count from below. -/
  complexityOn_spec : ∀ (S : Set (Fin n → Bool)) (f : (Fin n → Bool) → Bool),
    (∃ c : Circuit Boolean.signature n 1,
      c.ComputesOn Boolean.interpretation S (single f) ∧ c.size = complexityOn S f) ∧
    ∀ c : Circuit Boolean.signature n 1,
      c.ComputesOn Boolean.interpretation S (single f) → complexityOn S f ≤ c.size
  /-- Circuit complexity on all inputs. -/
  complexity : ((Fin n → Bool) → Bool) → ℕ
  /-- The unrestricted minimum is attained, and bounds every computing circuit from below. -/
  complexity_spec : ∀ f : (Fin n → Bool) → Bool,
    (∃ c : Circuit Boolean.signature n 1,
      c.Computes Boolean.interpretation (single f) ∧ c.size = complexity f) ∧
    ∀ c : Circuit Boolean.signature n 1,
      c.Computes Boolean.interpretation (single f) → complexity f ≤ c.size
  /-- Every string of length `2 ^ n` corresponds to exactly one Boolean function. -/
  truthTableEquiv : ((Fin n → Bool) → Bool) ≃ (Fin (2 ^ n) → Bool)
  /-- The correspondence lists values in the specified lexicographic order. -/
  truthTableEquiv_apply : ∀ f : (Fin n → Bool) → Bool, truthTableEquiv f = truthTable f
  /-- The predicate identifying De Morgan formulas. -/
  formula : Circuit Boolean.signature n 1 → Prop
  /-- Formulas are exactly the circuits whose operation gates have fan-out one. -/
  formula_iff : ∀ c : Circuit Boolean.signature n 1, formula c ↔ IsFormula c
  /-- The leaf size of each formula. -/
  formulaLeafSize : (c : Circuit Boolean.signature n 1) → formula c → ℕ
  /-- Leaf size counts input-leaf occurrences. -/
  formulaLeafSize_eq : ∀ (c : Circuit Boolean.signature n 1) (h : formula c),
    formulaLeafSize c h = leafSize c

/-- **The lexicographic enumeration of assignments is a bijection.** For every number $n$ of
inputs, the map that sends $i \in \{0, \dots, 2^n - 1\}$ to the assignment $x \in \{0,1\}^n$
with $x_j = \lfloor i / 2^{n-1-j} \rfloor \bmod 2$ for $0 \le j < n$, the $i$-th assignment in
lexicographic order with coordinate zero varying slowest, is a bijection from
$\{0, \dots, 2^n - 1\}$ onto $\{0,1\}^n$, where $0$ and $1$ stand for the two Boolean values.
This includes $n = 0$, where both sets have exactly one element.

Source: derived here. -/
theorem lexInput_bijective (n : ℕ) : Function.Bijective (lexInput n) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => ?_, by simp⟩
  refine Fin.ext (Nat.eq_of_testBit_eq fun k => ?_)
  by_cases hk : k < n
  · have h := congrFun hab ⟨n - 1 - k, by omega⟩
    simp only [lexInput, ← Nat.testBit_eq_decide_div_mod_eq] at h
    rwa [show n - 1 - (n - 1 - k) = k by omega] at h
  · have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le hpow),
      Nat.testBit_lt_two_pow (b.isLt.trans_le hpow)]

/-- **Circuit complexity of a Boolean function and truth tables.** For every number of inputs,
construct the attained minimum De Morgan gate counts `CC(f)` on all inputs and `CC_S(f)` on
each support `S`. De Morgan circuits use binary AND, binary OR, NOT and constants,
and count every operation gate. Construct the bijective truth-table correspondence listing
values in lexicographic order, and the formula predicate and leaf size: every formula gate has
fan-out one, and input leaves are counted with multiplicity. Output designations count as wire
uses, so a formula's root has one use. The specification includes zero inputs, with one input
assignment and a one-bit truth table.

Sources: S. Jukna, "Boolean Function Complexity: Advances and Frontiers", Springer, 2012.
V. Kabanets and J.-Y. Cai, "Circuit Minimization Problem", STOC 2000. -/
noncomputable def circuitComplexity (n : ℕ) : CircuitComplexitySpecification n where
  complexityOn S f := Circuits.complexityOn Boolean.interpretation S (single f)
  complexityOn_spec _ _ := ⟨exists_computesOn_size_eq_complexityOn, complexityOn_le_of_computesOn⟩
  complexity f := Circuits.complexity Boolean.interpretation (single f)
  complexity_spec _ := ⟨exists_computes_size_eq_complexity, complexity_le_of_computes⟩
  truthTableEquiv := (Equiv.ofBijective _ (lexInput_bijective n)).symm.arrowCongr (.refl Bool)
  truthTableEquiv_apply _ := rfl
  formula := IsFormula
  formula_iff _ := .rfl
  formulaLeafSize c _ := leafSize c
  formulaLeafSize_eq _ _ := rfl

/-- **Minimum Circuit Size Problem and its gap version.** For each arity $n$, interpret a string
$T$ of length $2^n$ as the truth table in lexicographic order of a Boolean function $f$. In MCSP
one asks, given $(T,b)$, whether the minimum De Morgan gate count of $f$ is at most $b$. With a
fixed size bound $s$, membership in $\mathrm{MCSP}[s]$ means that this count is at most $s(n)$.
For $s_1(n)\le s_2(n)$, the yes and no sets of $\mathrm{Gap\text{-}MCSP}[s_1,s_2]$ consist of
tables of complexity at most $s_1(n)$ and strictly greater than $s_2(n)$, respectively; the
intermediate values are outside the promise.

Source: V. Kabanets and J.-Y. Cai, *Circuit Minimization Problem*, STOC 2000,
[doi:10.1145/335305.335314](https://doi.org/10.1145/335305.335314), §1 (MCSP); I. C. Oliveira,
J. Pich and R. Santhanam, *Hardness Magnification near State-Of-The-Art Lower Bounds*, CCC 2019,
[doi:10.4230/LIPIcs.CCC.2019.27](https://doi.org/10.4230/LIPIcs.CCC.2019.27), Definition 9 (the
gap version, stated for $n\ge1$ and strictly separated bounds); the arity-zero table and equal
bounds are this definition's extension. -/
noncomputable def minimumCircuitSizeProblems (n : ℕ) (s s₁ s₂ : ℕ → ℕ) (h : s₁ ≤ s₂) :
    Set ((Fin (2 ^ n) → Bool) × ℕ) × Set (Fin (2 ^ n) → Bool) ×
      {p : Set (Fin (2 ^ n) → Bool) × Set (Fin (2 ^ n) → Bool) // Disjoint p.1 p.2} := by
  let spec := circuitComplexity n
  let size (t : Fin (2 ^ n) → Bool) := spec.complexity (spec.truthTableEquiv.symm t)
  refine ⟨{p | size p.1 ≤ p.2}, {t | size t ≤ s n},
    ⟨⟨{t | size t ≤ s₁ n}, {t | s₂ n < size t}⟩, ?_⟩⟩
  exact Set.disjoint_left.mpr fun _ hy hn => hn.not_ge (hy.trans (h n))

end Cslib.CircuitComplexityWanted
