/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Nat.Notation
public import MathlibExt.Combinatorics.Additive.Sidon
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.MinMax

/-!
# Sidon sets meeting every infinite progression

The sequence `s n = (n + 1)! + n` grows by more than a factor of two at each step, so its range is
Sidon. For any starting point `a` and positive step `d`, the index `n = a + d` gives a term of the
progression: `d` divides `(n + 1)!`.

## Record carried over from the retired wanted module

From `WantedExt/Combinatorics/SidonSetComplementProgressionErdosProblem198Wanted.lean`:

Source: T. F. Bloom, Erdős Problems, Problem #198, https://www.erdosproblems.com/198.

Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0,
record `EP-198`), CC BY 4.0.

Sidon sets are the canonical `Set.IsSidon` of MathlibExt (`a + b = c + d` forces `{a, b} = {c, d}`,
repeated summands included); an infinite progression is `a, a + d, a + 2d, …` with `d ≥ 1`. Compared
with the formal-conjectures statement `ErdosProblems/198.lean` (equivalent; no code imported).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SidonSetComplementProgressionErdosProblem198Wanted

/-- **Erdős Problem 198.** The proposition that the complement of every Sidon set
$A \subseteq \mathbb{N}$ contains an infinite arithmetic progression: for every Sidon set
$A \subseteq \mathbb{N}$ there are natural numbers $a$ and $d \ge 1$ such that $a + kd \notin A$
for every natural number $k$. -/
def sidonComplementContainsProgression : Prop :=
  ∀ A : Set ℕ, A.IsSidon → ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, a + k * d ∉ A

private def term (n : ℕ) : ℕ := (n + 1).factorial + n

private lemma double_lt_term_succ (n : ℕ) : 2 * term n < term (n + 1) := by
  have h := Nat.mul_le_mul_left n (Nat.factorial_pos (n + 1))
  simp only [Nat.mul_one] at h
  simp only [term, Nat.factorial_succ (n + 1), Nat.add_mul, Nat.one_mul]
  omega

/-- A sum of two terms determines the larger index and hence both summands. -/
private lemma isSidon_range_of_double_lt {f : ℕ → ℕ} (hgap : ∀ n, 2 * f n < f (n + 1)) :
    (Set.range f).IsSidon := by
  have hmono : Monotone f := (strictMono_nat_of_lt_succ fun n ↦ by
    have := hgap n
    omega).monotone
  have index_le {i j k : ℕ} (h : f i ≤ f j + f k) : i ≤ max j k := by
    by_contra! hlt
    have hj := hmono (le_max_left j k)
    have hk := hmono (le_max_right j k)
    have hi := (hgap (max j k)).trans_le (hmono hlt)
    omega
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ heq
  have hmax : max i j = max k l := le_antisymm
    (max_le (index_le (by omega)) (index_le (by omega)))
    (max_le (index_le (by omega)) (index_le (by omega)))
  have hmaxValue := congrArg f hmax
  simp only [hmono.map_max] at hmaxValue
  omega

/--
**Negation of Erdős Problem 198, as a statement.** It is not the case that the complement of every
Sidon set $A \subseteq \mathbb{N}$ contains an infinite arithmetic progression: there is a Sidon set
$A \subseteq \mathbb{N}$ such that for all natural numbers $a$ and $d \ge 1$ some term $a + kd$,
$k \in \mathbb{N}$, lies in $A$. Here $A$ is Sidon when $w + x = y + z$ with $w, x, y, z \in A$
forces $\{w, x\} = \{y, z\}$.

erdosproblems.com/198 states: "AlphaProof has found the following explicit construction:
$A = \{ (n+1)!+n : n\geq 0\}$. This is a Sidon set, and intersects every arithmetic progression,
since for any $a,d\in \mathbb{N}$, $(a+d+1)!+(a+d)\in A$, and $d$ divides $(a+d+1)!+d$." The site
also describes a lacunary construction that it calls "implicit in [Ba75]", J. E. Baumgartner's
paper.

As of 7 December 2026, the Lean statement `sidonComplementContainsProgression_refuted` is proved in
this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

Source: T. F. Bloom, Erdős Problems, Problem #198, https://www.erdosproblems.com/198 (status record:
teorth/erdosproblems at commit 7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines
3691–3695, informal status "disproved", last update 2025-11-23); J. E. Baumgartner, Partitioning
vector spaces, J. Combin. Theory Ser. A 18(2) (1975), 231–233,
https://doi.org/10.1016/0097-3165(75)90016-3, cited there for the implicit construction.
-/
public theorem sidonComplementContainsProgression_refuted :
    ¬ sidonComplementContainsProgression := by
  -- The witness is the set {(n + 1)! + n : n ≥ 0}, as on erdosproblems.com/198 (see the docstring).
  intro h
  obtain ⟨a, d, hd, hmiss⟩ := h (Set.range term) (isSidon_range_of_double_lt double_lt_term_succ)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hd (show d ≤ a + d + 1 by omega)
  apply hmiss (q + 1)
  refine ⟨a + d, ?_⟩
  simp only [term, hq, Nat.succ_mul, Nat.mul_comm d q]
  omega

end MathlibExt.Combinatorics.SidonSetComplementProgressionErdosProblem198Wanted
