/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Countable

public section

namespace Cslib.LanguageGeneration

def observationPrefix {U : Set String} (w : ℕ → U) (t : ℕ) : List U :=
  List.ofFn (fun i : Fin t => w i.val)

/-- **Generation in the limit.** Let $U$ be a countable set of strings and let $C$ be a countable
collection of infinite subsets of $U$. A Boolean oracle answers membership queries for each
language in $C$.

An enumeration of a target language $K$ is a sequence in $K$ in which every member of $K$ occurs;
repetitions are allowed. Write $p_t$ for its ordered prefix of length $t$, with $p_0$ empty.
A generator is a function $g$ from finite sequences in $U$ to $U$. It generates from $K$ in the
limit if every enumeration of $K$ has a threshold after which, at every step $t$, the string
$g(p_t)$ belongs to $K$ and has not appeared in $p_t$. The collection $C$ is generatable in the
limit if a single generator generates from each language in $C$. These are definitions, not an
assertion that every collection is generatable. No computability condition is imposed.

Source: J. Kleinberg and S. Mullainathan,
[Language Generation in the Limit](https://arxiv.org/abs/2404.06757v1), NeurIPS 2024, §2.

Source: J. Li, V. Raman and A. Tewari,
[Generation through the Lens of Learning Theory](https://arxiv.org/abs/2410.13714v5),
COLT 2025, §§2.1–2.2, Definitions 2.1–2.2 and Remark 2.3. -/
def_wanted generationInTheLimit (U : Set String) (C : Set (Set U))
    (hU : U.Countable) (hC : C.Countable)
    (hInfinite : ∀ K : Set U, K ∈ C → K.Infinite)
    (membershipOracle : C → U → Bool)
    (hMembershipOracle : ∀ (L : C) (x : U),
      membershipOracle L x = true ↔ x ∈ (L : Set U)) :
    { predicates :
        (Set U → (ℕ → U) → Prop) ×
        ((List U → U) → Set U → Prop) × Prop //
      let isEnumeration := predicates.1
      let generatesFrom := predicates.2.1
      let generatable := predicates.2.2
      (∀ (K : Set U) (w : ℕ → U), isEnumeration K w ↔
        (∀ n : ℕ, w n ∈ K) ∧ ∀ x : U, x ∈ K → ∃ n : ℕ, w n = x) ∧
      (∀ (g : List U → U) (K : Set U), generatesFrom g K ↔
        ∀ w : ℕ → U, isEnumeration K w →
          ∃ tStar : ℕ, ∀ t : ℕ, tStar ≤ t →
            g (observationPrefix w t) ∈ K ∧
              g (observationPrefix w t) ∉ observationPrefix w t) ∧
      (generatable ↔ ∃ g : List U → U, ∀ K : Set U, K ∈ C → generatesFrom g K) }

end Cslib.LanguageGeneration
