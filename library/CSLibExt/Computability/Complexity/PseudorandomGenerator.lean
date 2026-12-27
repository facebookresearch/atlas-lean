/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import MathlibExt.Complexity.SeededDecisionSimulation

/-!
# Pseudorandom generators against circuits

Let `ℓ : ℕ → ℕ` with `ℓ(n) < n` for `n ≥ 1`, and let `s` and `ε` be real functions of `n`. A
family of maps `Gₙ : {0,1}^ℓ(n) → {0,1}^n` is an `(s, ε)`-pseudorandom generator when, for every
`n`, every Boolean circuit `C` with `n` inputs and size at most `s(n)` distinguishes the image of a
uniform seed from a uniform `n`-bit string with advantage at most `ε(n)`
(`IsPseudorandomGenerator`). For derandomization one further requires that `Gₙ` be computable
in time `2^{O(ℓ(n))}` (`ComputableInExpSeedTime`).

## Conventions

* Boolean circuit with `n` inputs: a `List (ACGate n)` that is `WellFormedCircuit`, `IsModFree`
  and `IsFanInLeTwo`; size: its length; output `1`: its last gate is true.
* Advantage at most `ε(n)`: `Complexity.SeededDecisionSimulation.Fools`, uniform seeds and strings.
* `ℓ(n) < n`: required for every `n ≥ 1`.
* Time `2^{O(ℓ(n))}`: `Turing.MultiTapeTM.ComputableInTimeAndSpace` on the encoding of
  `(n, z)`, within `c 2^{c ℓ(n)} + c` steps.

## Main definitions

* `Cslib.Complexity.Derandomization.IsPseudorandomGenerator`.
* `Cslib.Complexity.Derandomization.ComputableInExpSeedTime`.

## References

* [S. Vadhan, *Pseudorandomness* (not read; unverified)][vadhan2012pseudorandomness]
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Complexity.Derandomization

open Cslib.Complexity.Classes
open Complexity.SeededDecisionSimulation (Fools)

/-- **Pseudorandom generator against circuits.** Let $\ell : \mathbb{N} \to \mathbb{N}$, let
$s, \varepsilon : \mathbb{N} \to \mathbb{R}$, and for each $n$ let
$G_n : \{0,1\}^{\ell(n)} \to \{0,1\}^n$. A Boolean circuit with $n$ inputs is a well-formed flat
circuit whose gates are inputs, constants, negations, and conjunctions and disjunctions of at most
two earlier gates; its size is its number of gates, and it outputs $1$ on an input when it has a
last gate and that gate is true there. For $k \in \mathbb{N}$ let $U_k$ be uniform on
$\{0,1\}^k$. The family $(G_n)$ is an $(s, \varepsilon)$-pseudorandom generator if
$\ell(n) < n$ for every $n \ge 1$ and, for every $n$ and every Boolean circuit $C$ with $n$ inputs
and size at most $s(n)$,

$$\bigl|\Pr[C(G_n(U_{\ell(n)})) = 1] - \Pr[C(U_n) = 1]\bigr| \le \varepsilon(n).$$

Source: [S. Vadhan, *Pseudorandomness* (not read; unverified)][vadhan2012pseudorandomness]; S. Arora
and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009 (not
read; unverified). -/
def IsPseudorandomGenerator (ℓ : ℕ → ℕ) (s ε : ℕ → ℝ)
    (G : (n : ℕ) → (Fin (ℓ n) → Bool) → Fin n → Bool) : Prop :=
  (∀ n, 0 < n → ℓ n < n) ∧
    ∀ n, Fools (G n)
      {T | ∃ C : List (ACGate n), WellFormedCircuit C ∧ IsModFree C ∧ IsFanInLeTwo C ∧
        (C.length : ℝ) ≤ s n ∧ T = fun x => decide ((circuitEval C x).getLast? = some true)}
      (ε n)

/-- **Computable in time exponential in the seed length.** Let $\ell : \mathbb{N} \to \mathbb{N}$
and for each $n$ let $G_n : \{0,1\}^{\ell(n)} \to \{0,1\}^n$. The family $(G_n)$ is computable in
time $2^{O(\ell(n))}$ if there are a constant $c \in \mathbb{N}$ and a deterministic multi-tape
Turing machine with a binary alphabet and finitely many states that halts on every input and that,
for every $n$ and every $z \in \{0,1\}^{\ell(n)}$, on the canonical bitstring encoding of the pair
$(n, z)$ outputs the bits of $G_n(z)$ within $c \cdot 2^{c \ell(n)} + c$ steps.

Source: [S. Vadhan, *Pseudorandomness* (not read; unverified)][vadhan2012pseudorandomness]; S. Arora
and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009 (not
read; unverified). -/
def ComputableInExpSeedTime (ℓ : ℕ → ℕ)
    (G : (n : ℕ) → (Fin (ℓ n) → Bool) → Fin n → Bool) : Prop :=
  ∃ c : ℕ, ∃ evalG : List Bool → List Bool, ∃ t s : List Bool → ℕ,
    Turing.MultiTapeTM.ComputableInTimeAndSpace evalG (Function.Embedding.refl _)
      (Function.Embedding.refl _) t s ∧
    ∀ n, ∀ z : Fin (ℓ n) → Bool,
      evalG (MetaMathlibExt.BitstringEncoding.bitEncode (n, List.ofFn z)) = List.ofFn (G n z) ∧
        t (MetaMathlibExt.BitstringEncoding.bitEncode (n, List.ofFn z)) ≤ c * 2 ^ (c * ℓ n) + c

end Cslib.Complexity.Derandomization
