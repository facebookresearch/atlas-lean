/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs

/-!
# Trace encoding of counter configurations

For `n` instruction labels `ℓ₁, …, ℓₙ`, the propositions `A = {ℓ₁, …, ℓₙ, c₁, c₂, t}` are the
labels, two counter markers and a countdown marker, and traces run over two disjoint copies of
`A`. The projection of a trace onto one copy encodes a tuple `(ℓᵢ, v₁, v₂, d)`, of an
instruction label, two counter values and a countdown, when `ℓᵢ` is the only instruction label at
position zero, each counter marker `c_x` occurs exactly at position `v_x`, and `t` occurs exactly
at position `d`; instruction labels at positive positions are unrestricted.

## Main definitions

* `Cslib.Temporal.CounterConfigurationEncoding.Atom n`: the propositions `ℓ₁, …, ℓₙ, c₁, c₂, t`.
* `Cslib.Temporal.CounterConfigurationEncoding.Configuration n`: the tuples `(ℓᵢ, v₁, v₂, d)`,
  with `Configuration.ordinary` their ordinary configurations `(ℓᵢ, v₁, v₂)`.
* `Cslib.Temporal.CounterConfigurationEncoding.projection w r`: the `r`th projection of a
  trace `w`.
* `Cslib.Temporal.CounterConfigurationEncoding.Encodes w r c`: the `r`th projection of `w`
  encodes `c`.
* `Cslib.Temporal.CounterConfigurationEncoding.IsValidPair w`: both projections of `w` encode
  tuples, that is, `w` is a valid pair of encoded configurations.

## Conventions

* A trace is a map `ℕ → Set (Fin 2 × Atom n)`; the copy `r` of a proposition `a` is `(r, a)`.
* The copies `1, 2` and the counters `c₁, c₂` of the page are indexed by `0, 1 : Fin 2`.
* The instruction label `ℓᵢ₊₁` is `label i`, for `i : Fin n`.
-/

@[expose] public section

namespace Cslib.Temporal.CounterConfigurationEncoding

-- The propositions `A = {ℓ₁, …, ℓₙ, c₁, c₂, t}`: the instruction labels `ℓᵢ₊₁ = label i` for
-- `i : Fin n`, the counter markers `c_{x+1} = counter x` for `x : Fin 2`, and the countdown
-- marker `t`.
@[nolint docBlame]
inductive Atom (n : ℕ) where
  /-- The instruction label `ℓᵢ₊₁`. -/
  | label (i : Fin n)
  /-- The counter marker `c_{x+1}`. -/
  | counter (x : Fin 2)
  /-- The countdown marker `t`. -/
  | countdown

-- A tuple `(ℓᵢ, v₁, v₂, d)`: an instruction label, the values `v₁` and `v₂` of the two counters,
-- and the countdown `d`.
@[nolint docBlame]
structure Configuration (n : ℕ) where
  /-- The instruction label `ℓᵢ₊₁`, given by its index `i`. -/
  label : Fin n
  /-- The counter values, `v₁ = counter 0` and `v₂ = counter 1`. -/
  counter : Fin 2 → ℕ
  /-- The countdown `d`. -/
  countdown : ℕ

-- The ordinary configuration `(ℓᵢ, v₁, v₂)` of the tuple `(ℓᵢ, v₁, v₂, d)`: the instruction
-- label and the two counter values.
@[nolint docBlame]
def Configuration.ordinary {n : ℕ} (c : Configuration n) : Fin n × ℕ × ℕ :=
  (c.label, c.counter 0, c.counter 1)

-- The `r`th projection `w^r(k) = {a ∈ A | a^r ∈ w(k)}` of a trace `w` over the two copies of
-- `A`, the copy `r` of `a` being `(r, a)`.
@[nolint docBlame]
def projection {n : ℕ} (w : ℕ → Set (Fin 2 × Atom n)) (r : Fin 2) (k : ℕ) : Set (Atom n) :=
  {a | (r, a) ∈ w k}

/-- **Trace encoding of counter configurations.** Let $n$ be a natural number and let
$A = \{\ell_1, \ldots, \ell_n, c_1, c_2, t\}$ consist of distinct propositions, with
$\ell_1, \ldots, \ell_n$ the instruction labels. Write $A^r = \{a^r : a \in A\}$ for two disjoint
copies of $A$, indexed by $r \in \{1, 2\}$. For a trace $w : \mathbb{N} \to 2^{A^1 \cup A^2}$,
with positions numbered from zero, the $r$th projection is
$w^r(k) = \{a \in A : a^r \in w(k)\}$. The projection $w^r$ encodes the tuple
$(\ell_i, v_1, v_2, d)$, with $1 \le i \le n$ and $v_1, v_2, d \in \mathbb{N}$, when $\ell_i$ is the
only instruction label in $w^r(0)$, for each $x \in \{1, 2\}$ the marker $c_x$ occurs exactly at
position $v_x$ (that is, $c_x \in w^r(k)$ if and only if $k = v_x$), and $t$ occurs exactly at
position $d$. Instruction labels at positive positions are unrestricted.

The Lean form, for every natural number $n$ where the page takes $n$ positive, is introduced here.

Source: as defined on the repository page [Trace encoding of counter configurations](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/Logic/temporal-logic/temporal-specification/temporal-safety-and-liveness-in-hyperltl/counter-configuration-trace-encoding.md),
which credits R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, *Deciding
hyperproperties combined with functional specifications* (Appendix A, proof of Theorem 3.11)
(not read; unverified). -/
def Encodes {n : ℕ} (w : ℕ → Set (Fin 2 × Atom n)) (r : Fin 2) (c : Configuration n) : Prop :=
  (∀ i, Atom.label i ∈ projection w r 0 ↔ i = c.label) ∧
    (∀ x k, Atom.counter x ∈ projection w r k ↔ k = c.counter x) ∧
    ∀ k, Atom.countdown ∈ projection w r k ↔ k = c.countdown

-- A valid pair of encoded configurations: a trace both of whose projections encode tuples.
@[nolint docBlame]
def IsValidPair {n : ℕ} (w : ℕ → Set (Fin 2 × Atom n)) : Prop :=
  ∀ r, ∃ c, Encodes w r c

end Cslib.Temporal.CounterConfigurationEncoding
