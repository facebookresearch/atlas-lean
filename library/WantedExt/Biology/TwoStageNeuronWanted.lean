/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Hom.Basic

/-!
# Dendritic computation of positive Boolean functions

An input is the set of positions carrying a one. The order on inputs is inclusion and the
order on outputs is `false ≤ true`. A neuron is a finite family of sub-units and a real
somatic threshold. For a complete normal form we index the family by its prime supports.
-/

@[expose] public section

namespace TwoStageNeuron

open scoped NNReal

/-- **Dendritic sub-unit.** On $n$ binary inputs a sub-unit has one nonnegative real weight
per input and a nondecreasing activation from the nonnegative reals to themselves.

Source: [R. D. Cazé, M. Humphries and B. Gutkin, *Passive dendrites enable single neurons to
compute linearly non-separable functions* (Eq. (2))][caze2013passive] (not read; unverified). -/
structure Subunit (n : ℕ) where
  /-- Weights of the input coordinates. -/
  weight : Fin n → ℝ≥0
  /-- Dendritic activation. -/
  activation : ℝ≥0 →o ℝ≥0

variable {n : ℕ}

/-- **Dendritic response.** For a sub-unit with nonnegative weights and nondecreasing
activation, apply the activation to the sum of the weights at the active input positions.

Source: [R. D. Cazé, M. Humphries and B. Gutkin, *Passive dendrites enable single neurons to
compute linearly non-separable functions* (Eq. (2))][caze2013passive] (not read; unverified). -/
noncomputable def Subunit.response (u : Subunit n) (x : Finset (Fin n)) : ℝ≥0 :=
  u.activation (∑ i ∈ x, u.weight i)

/-- **Somatic output of a two-stage neuron.** For a finite family of sub-units on the same
binary inputs, the output is one exactly when the sum of the dendritic responses reaches or
exceeds the real threshold. The empty family contributes zero.

Source: [R. D. Cazé, M. Humphries and B. Gutkin, *Passive dendrites enable single neurons to
compute linearly non-separable functions* (Eq. (2))][caze2013passive] (not read; unverified). -/
noncomputable def output {J : Type} [Fintype J] (u : J → Subunit n) (θ : ℝ)
    (x : Finset (Fin n)) : Bool :=
  decide (θ ≤ ∑ j, ((u j).response x : ℝ))

/-- **Sub-linearity on a set.** Let $g : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ and
$D \subseteq \mathbb{R}_{\ge 0}$. Then $g$ is sub-linear on $D$ if there are $a,b$ with
$a,b,a+b$ in $D$ and $g(a+b) < g(a)+g(b)$.

Source: [R. D. Cazé, M. Humphries and B. Gutkin, *Passive dendrites enable single neurons to
compute linearly non-separable functions* (Materials and Methods, Lemmas 1–3)][caze2013passive]
(not read; unverified). -/
def IsSublinearOn (g : ℝ≥0 → ℝ≥0) (D : Set ℝ≥0) : Prop :=
  ∃ a ∈ D, ∃ b ∈ D, a + b ∈ D ∧ g (a + b) < g a + g b

/-- **Supra-linearity on a set.** Let $g : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ and
$D \subseteq \mathbb{R}_{\ge 0}$. Then $g$ is supra-linear on $D$ if there are $a,b$ with
$a,b,a+b$ in $D$ and $g(a+b) > g(a)+g(b)$.

Source: [R. D. Cazé, M. Humphries and B. Gutkin, *Passive dendrites enable single neurons to
compute linearly non-separable functions* (Materials and Methods, Lemmas 1–3)][caze2013passive]
(not read; unverified). -/
def IsSupralinearOn (g : ℝ≥0 → ℝ≥0) (D : Set ℝ≥0) : Prop :=
  ∃ a ∈ D, ∃ b ∈ D, a + b ∈ D ∧ g a + g b < g (a + b)

/-- **Term implementation.** On each binary input a sub-unit's response vanishes exactly
when some variable of the given positive conjunction is off. The empty conjunction is true.

Source: [R. D. Cazé, M. Humphries and B. Gutkin, *Passive dendrites enable single neurons to
compute linearly non-separable functions* (Propositions 1–3)][caze2013passive]
(not read; unverified). -/
def Subunit.ImplementsTerm (u : Subunit n) (t : Finset (Fin n)) : Prop :=
  ∀ x, u.response x = 0 ↔ ¬ t ⊆ x

/-- **Clause implementation.** One positive height works for every input: the response equals
that height when any variable of the positive disjunction is on, and zero otherwise. The empty
disjunction is false.

Source: [R. D. Cazé, M. Humphries and B. Gutkin, *Passive dendrites enable single neurons to
compute linearly non-separable functions* (Propositions 1–3)][caze2013passive]
(not read; unverified). -/
def Subunit.ImplementsClause (u : Subunit n) (c : Finset (Fin n)) : Prop :=
  ∃ h : ℝ≥0, 0 < h ∧ ∀ x, u.response x = if Disjoint c x then 0 else h

open Classical in
/-- **Two-stage neurons and positive Boolean functions.** Cazé, Humphries and Gutkin state the
following results for binary inputs. A neuron has finitely many sub-units with nonnegative
weights and nondecreasing nonnegative activations. Its output tests whether the sum of their
responses is at least the somatic threshold. A positive function is monotone in the active set.
Prime terms and clauses are inclusion-minimal positive conjunctions implying the function and
positive disjunctions implied by it, respectively. Implementation through a complete form
requires agreement of the output on every input and one implementing sub-unit per prime support.

* Every such neuron's output is positive.
* Every positive function admits a complete DNF implementation by spiking sub-units. A spike
  has fixed positive height at and above its threshold and vanishes below it. We allow a zero
  threshold for the empty conjunction.
* Every positive function admits a complete CNF implementation with a choice of spiking or
  saturating activation for each clause. A saturating activation is linear with positive slope
  up to a positive ceiling and constant thereafter.
* A strictly sub-linear activation (sub-linear but not supra-linear on the nonnegative reals)
  cannot implement a term on two or more variables. No entirely saturating neuron implements
  a positive function through its complete DNF if it has such a prime term.

Source: [R. D. Cazé, M. Humphries and B. Gutkin, *Passive dendrites enable single neurons to
compute linearly non-separable functions* (Eq. (2), Propositions 1–3 and Materials and Methods,
Lemmas 1–3)][caze2013passive] (not read; unverified). -/
theorem_wanted positive_boolean_functions (n : ℕ) :
    let X := Finset (Fin n)
    let spiking (u : Subunit n) := ∃ t h : ℝ≥0, 0 < h ∧
      ∀ s, u.activation s = if t ≤ s then h else 0
    let saturating (u : Subunit n) := ∃ k h : ℝ≥0, 0 < k ∧ 0 < h ∧
      ∀ s, u.activation s = min (k * s) h
    let strictlySublinear (u : Subunit n) :=
      IsSublinearOn u.activation Set.univ ∧ ¬ IsSupralinearOn u.activation Set.univ
    let primeTerms (f : X → Bool) := {t : X // Minimal (fun s => ∀ x, s ⊆ x → f x = true) t}
    let primeClauses (f : X → Bool) :=
      {c : X // Minimal (fun s => ∀ x, f x = true → ¬ Disjoint s x) c}
    let throughDNF (f : X → Bool) (u : primeTerms f → Subunit n) (θ : ℝ) :=
      output u θ = f ∧ ∀ t, (u t).ImplementsTerm t.val
    let throughCNF (f : X → Bool) (u : primeClauses f → Subunit n) (θ : ℝ) :=
      output u θ = f ∧ ∀ c, (u c).ImplementsClause c.val
    (∀ (m : ℕ) (u : Fin m → Subunit n) (θ : ℝ), Monotone (output u θ)) ∧
    (∀ f : X → Bool, Monotone f →
      ∃ u θ, throughDNF f u θ ∧ ∀ t, spiking (u t)) ∧
    (∀ f : X → Bool, Monotone f → ∀ spike : primeClauses f → Bool,
      ∃ u θ, throughCNF f u θ ∧ ∀ c, if spike c then spiking (u c) else saturating (u c)) ∧
    (∀ (u : Subunit n) (t : X), strictlySublinear u → 2 ≤ t.card → ¬ u.ImplementsTerm t) ∧
    (∀ f : X → Bool, Monotone f → (∃ t : primeTerms f, 2 ≤ t.val.card) →
      ¬ ∃ u θ, throughDNF f u θ ∧ ∀ t, saturating (u t))

end TwoStageNeuron
