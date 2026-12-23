/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.Language
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.Reduce
public import Mathlib.Computability.TuringMachine.PostTuringMachine

@[expose] public section

namespace WantedExt.QuantumInformation.PaddedHaltingWanted

/-- **The padded halting problem.** Fix a single-tape Turing machine $M$ with a finite tape
alphabet, a distinguished blank symbol, finitely many states and a designated initial state.
Identify the binary symbols $0$ and $1$ with distinct nonblank tape symbols. Assume halting
universality: there is a computable map $e$ from pairs $(c,n)$ of partial recursive program codes
and natural numbers to finite binary strings such that $M$ halts on $e(c,n)$ if and only if $c$
halts on $n$.

For $f : \mathbb{N} \to \mathbb{N}$ satisfying $f(n) \ge n$ for every $n$, construct the pair of
languages $\mathrm{HALTING}$ and $\mathrm{PADDEDHALTING}_f$ characterized by
$x \in \mathrm{HALTING} \iff M \text{ halts on } x$ and
$y \in \mathrm{PADDEDHALTING}_f \iff
\exists x \in \mathrm{HALTING},\; y = x0^{(f(|x|)-|x|)}$.
Both languages consist of finite binary strings, including the empty string as a possible input;
$|x|$ is the length of $x$ and $x0^k$ is $x$ followed by $k$ zeros. The case $f(n)=n$ is allowed
and satisfies $\mathrm{PADDEDHALTING}_f = \mathrm{HALTING}$.

Source: E. Culf, K. Mastel, C. Paddock and T. Spirig, "The quantum smooth label cover problem is
undecidable", ICALP 2026, LIPIcs 374, article 71, Definition 17 (p. 71:16),
doi:10.4230/LIPIcs.ICALP.2026.71. -/
public def_wanted paddedHalting {Γ Λ : Type*} [Fintype Γ] [Inhabited Γ]
    [Fintype Λ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ)
    (input : Bool ↪ Γ) (hInput : ∀ b, input b ≠ default)
    (hUniversal : ManyOneReducible
      (fun p : Nat.Partrec.Code × ℕ => (p.1.eval p.2).Dom)
      (fun x : List Bool => (Turing.TM0.eval M (x.map input)).Dom))
    (f : ℕ → ℕ) (hf : ∀ n, n ≤ f n) :
    { languages : Language Bool × Language Bool //
      (∀ x : List Bool,
        x ∈ languages.1 ↔ (Turing.TM0.eval M (x.map input)).Dom) ∧
      (∀ y : List Bool,
        y ∈ languages.2 ↔ ∃ x : List Bool, x ∈ languages.1 ∧
          y = x ++ List.replicate (f x.length - x.length) false) ∧
      (f = id → languages.2 = languages.1) }

end WantedExt.QuantumInformation.PaddedHaltingWanted
