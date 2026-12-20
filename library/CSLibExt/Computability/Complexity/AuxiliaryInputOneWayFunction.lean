/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes

/-!
# Auxiliary-input one-way functions

A polynomial-time computable family of functions indexed by an auxiliary input is one-way against
a class of adversaries when, for every adversary of the class and every large enough length, some
auxiliary input of that length makes the family hard to invert for that adversary. The hard
auxiliary input may depend on the adversary. Inputs, images and coins are bitstrings, and an
inverter's output is read as in `Cslib.Complexity.Classes.invertSucc`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Classes

open MetaMathlibExt.ComplexityTheory

/-- **Auxiliary-input one-way functions.** Let $p$ be a polynomial with natural-number
coefficients and let $f$ assign to each bitstring $z$ (the auxiliary input) and each bitstring $x$
of length $p(|z|)$ a bitstring $f_z(x)$. An adversary is a pair $(m, A)$ of a function
$m : \mathbb{N} \to \mathbb{N}$ and a map $A$ from triples $(z, y, r)$ of bitstrings to
bitstrings: on auxiliary input $z$ and image $y$, it draws a uniformly random coin string $r$ of
length $m(|z|)$ and outputs $A(z, y, r)$. For a set $\mathcal{C}$ of adversaries, $f$ is an
auxiliary-input one-way function secure against $\mathcal{C}$ when two conditions hold. First,
$f$ is polynomial-time computable: some polynomial-time computable function maps the pair
$(z, x)$ to $f_z(x)$ for all $z$ and $x$. Second, for every adversary $(m, A)$ in $\mathcal{C}$
there are a negligible function $\varepsilon$ and an $N \in \mathbb{N}$ such that for every
$n \ge N$ some auxiliary input $z$ of length $n$ makes the probability that $f_z(x') = f_z(x)$
less than $\varepsilon(n)$. Here $x$ and $r$ are independent and uniform among the bitstrings of
lengths $p(n)$ and $m(n)$, and $x'$ is the bitstring of length $p(n)$ whose $i$-th bit is the
$i$-th bit of $A(z, f_z(x), r)$, or false when that output has no $i$-th bit. A function
$\varepsilon$ from $\mathbb{N}$ to the rationals is negligible when for every $c \in \mathbb{N}$,
$\varepsilon(n) \le 1/n^c$ for all large enough $n$.

The class $\mathcal{C}$ is arbitrary: for instance, probabilistic polynomial-time adversaries are
given by a polynomial $m$ and a polynomial-time computable $A$, and deterministic ones by $m = 0$.

Source: S. Hirahara and M. Nanashima, "One-Way Functions and Zero Knowledge", STOC 2024, ECCC
TR24-063, Definition 4.6 (not read; unverified). -/
def IsAuxiliaryInputOneWayFunction (p : Polynomial ℕ)
    (f : (z : List Bool) → (Fin (p.eval z.length) → Bool) → List Bool)
    (C : Set ((ℕ → ℕ) × (List Bool × List Bool × List Bool → List Bool))) : Prop :=
  (∃ evalf : List Bool × List Bool → List Bool, IsPolyTime evalf ∧
    ∀ (z : List Bool) (x : Fin (p.eval z.length) → Bool), evalf (z, List.ofFn x) = f z x) ∧
  ∀ A ∈ C, ∃ ε : ℕ → ℚ, Negligible ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ z : List Bool, z.length = n ∧
      (Set.ncard {q : (Fin (p.eval z.length) → Bool) × (Fin (A.1 z.length) → Bool) |
          f z (fun i => (A.2 (z, f z q.1, List.ofFn q.2)).getD i.val false) = f z q.1} : ℚ) /
        (2 : ℚ) ^ (p.eval z.length + A.1 z.length) < ε n

end Cslib.Complexity.Classes
