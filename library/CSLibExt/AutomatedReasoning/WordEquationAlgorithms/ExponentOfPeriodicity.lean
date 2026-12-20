/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.LengthMinimalWordSolutions
public import Mathlib.Order.Lattice.Nat

/-!
# Exponent of periodicity

The exponent of periodicity of a word is the largest `k` such that `u ^ k` is a factor of the word
for some nonempty word `u`, and `0` if there is none; its letter version restricts `u` to single
letters. The exponent of periodicity of a word equation with a nonerasing solution is the largest
exponent of periodicity of the solution words of its length-minimal solutions.

## Main definitions

* `Cslib.AutomatedReasoning.StringConstraints.exponentOfPeriodicity w`: the exponent of
  periodicity `per(w)` of a word `w`.
* `Cslib.AutomatedReasoning.StringConstraints.letterExponentOfPeriodicity w`: its letter version
  `per_A(w)`, the length of the longest block of one letter in `w`.
* `Cslib.AutomatedReasoning.StringConstraints.WordEq.exponentOfPeriodicity e`: the exponent of
  periodicity `per(U = V)` of a word equation `e`.
* `Cslib.AutomatedReasoning.StringConstraints.WordEq.letterExponentOfPeriodicity e`: its letter
  version `per_A(U = V)`.

## Implementation notes

Words are lists, factors are infixes (`List.IsInfix`), and each maximum is an `sSup` of natural
numbers.

## References

* [Exponent of periodicity](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/TheoryOfComputation/decision-procedures/word-equation-algorithms/minimal-solutions/exponent-of-periodicity.md)
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.StringConstraints

variable {α V : Type*}

-- The exponent of periodicity `per(w)` of a word `w`: the largest `k` such that `u ^ k` is a
-- factor of `w` for some nonempty word `u`, and `0` if there is no such `k ≥ 1`.
@[nolint docBlame]
noncomputable def exponentOfPeriodicity (w : List α) : ℕ :=
  sSup ({0} ∪ {k | 1 ≤ k ∧ ∃ u : List α, u ≠ [] ∧ (List.replicate k u).flatten <:+: w})

-- The letter exponent of periodicity `per_A(w)` of a word `w`: the largest `k` such that `a ^ k`
-- is a factor of `w` for some letter `a`, and `0` if there is no such `k ≥ 1`.
@[nolint docBlame]
noncomputable def letterExponentOfPeriodicity (w : List α) : ℕ :=
  sSup ({0} ∪ {k | 1 ≤ k ∧ ∃ a : α, List.replicate k a <:+: w})

-- The length of `w` bounds every exponent `k` in the definition of `per(w)`.
private theorem length_mem_upperBounds (w : List α) :
    w.length ∈ upperBounds
      ({0} ∪ {k | 1 ≤ k ∧ ∃ u : List α, u ≠ [] ∧ (List.replicate k u).flatten <:+: w}) := by
  rintro k (hk | ⟨-, u, hu, h⟩)
  · rw [Set.mem_singleton_iff.mp hk]
    exact Nat.zero_le _
  · have hl := h.length_le
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate_nat] at hl
    exact (Nat.le_mul_of_pos_right k (List.length_pos_iff.mpr hu)).trans hl

-- The length of `w` bounds every exponent `k` in the definition of `per_A(w)`.
private theorem length_mem_upperBounds_letter (w : List α) :
    w.length ∈ upperBounds ({0} ∪ {k | 1 ≤ k ∧ ∃ a : α, List.replicate k a <:+: w}) := by
  rintro k (hk | ⟨-, a, h⟩)
  · rw [Set.mem_singleton_iff.mp hk]
    exact Nat.zero_le _
  · simpa using h.length_le

-- The exponent of periodicity of a word is at most its length.
theorem exponentOfPeriodicity_le_length (w : List α) : exponentOfPeriodicity w ≤ w.length :=
  csSup_le ⟨0, Or.inl rfl⟩ (length_mem_upperBounds w)

-- Every power `u ^ k` of a nonempty word `u` that is a factor of `w` has `k ≤ per(w)`.
theorem le_exponentOfPeriodicity {w u : List α} {k : ℕ} (hu : u ≠ [])
    (h : (List.replicate k u).flatten <:+: w) : k ≤ exponentOfPeriodicity w := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  · exact le_csSup ⟨_, length_mem_upperBounds w⟩ (Or.inr ⟨hk, u, hu, h⟩)

-- The letter exponent of periodicity of a word is at most its length.
theorem letterExponentOfPeriodicity_le_length (w : List α) :
    letterExponentOfPeriodicity w ≤ w.length :=
  csSup_le ⟨0, Or.inl rfl⟩ (length_mem_upperBounds_letter w)

-- Every block `a ^ k` of a letter `a` that is a factor of `w` has `k ≤ per_A(w)`.
theorem le_letterExponentOfPeriodicity {w : List α} {a : α} {k : ℕ}
    (h : List.replicate k a <:+: w) : k ≤ letterExponentOfPeriodicity w := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  · exact le_csSup ⟨_, length_mem_upperBounds_letter w⟩ (Or.inr ⟨hk, a, h⟩)

namespace WordEq

/-- **Exponent of periodicity.** Let $A$ be an alphabet, a set of letters that need not be finite.
For a word $w \in A^*$ the exponent of periodicity is

$$
\mathrm{per}(w) = \max \big( \{0\} \cup
\{ k \ge 1 : u^k \text{ is a factor of } w \text{ for some } u \in A^+ \} \big) ,
$$

where every such $k$ is at most the length of $w$; so $\mathrm{per}(\varepsilon) = 0$ and
$\mathrm{per}(w) \ge 1$ for nonempty $w$. The $A$-exponent of periodicity $\mathrm{per}_A(w)$ is
defined in the same way with $u$ restricted to single letters $u \in A$; it is the length of the
longest block $a^\ell$ in $w$, and $0$ for $w = \varepsilon$. For a word equation $U = V$ over $A$
that has a nonerasing solution, its exponent of periodicity is

$$
\mathrm{per}(U = V) = \max \{ \mathrm{per}(\sigma(U)) :
\sigma \text{ a length-minimal solution of } U = V \},
$$

and its $A$-exponent of periodicity is defined in the same way with $\mathrm{per}_A$. Both maxima
exist. For an equation without nonerasing solutions, such as $X = \varepsilon$, there is no
length-minimal solution, and both exponents of periodicity are $0$ by convention.

The Lean form, over an arbitrary alphabet and with the value $0$ for equations without nonerasing
solutions, is introduced here.

Source: as defined on the repository page
[Exponent of periodicity](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/TheoryOfComputation/decision-procedures/word-equation-algorithms/minimal-solutions/exponent-of-periodicity.md),
which credits A. Jeż (*Recompression: a simple and powerful technique for word equations*,
arXiv:1203.3705v3, Definition 5 (Section 8, "Exponent of periodicity"), with the informal definition
in Section 1) and V. Diekert (*Makanin's Algorithm for Solving Word Equations with Regular
Constraints*, Report Nr. 1998/02, Universität Stuttgart, Definition 2.4 (Section 2.2), the same
notion written exp(w)) for words over a finite alphabet (not read; unverified). -/
noncomputable def exponentOfPeriodicity (e : WordEq α V) : ℕ :=
  sSup ((fun σ => StringConstraints.exponentOfPeriodicity (evalWord σ e.lhs)) ''
    {σ | e.IsLengthMinimal σ})

-- The letter exponent of periodicity `per_A(U = V)` of a word equation `e`: the largest letter
-- exponent of periodicity of the solution words of its length-minimal solutions.
@[nolint docBlame]
noncomputable def letterExponentOfPeriodicity (e : WordEq α V) : ℕ :=
  sSup ((fun σ => StringConstraints.letterExponentOfPeriodicity (evalWord σ e.lhs)) ''
    {σ | e.IsLengthMinimal σ})

variable (e : WordEq α V)

-- With a nonerasing solution, `per(U = V)` is the greatest value of `per(σ(U))` over the
-- length-minimal solutions `σ`.
theorem isGreatest_exponentOfPeriodicity (h : ∃ σ, e.NonerasingSolution σ) :
    IsGreatest ((fun σ => StringConstraints.exponentOfPeriodicity (evalWord σ e.lhs)) ''
      {σ | e.IsLengthMinimal σ}) e.exponentOfPeriodicity := by
  obtain ⟨σ, hσ⟩ := e.exists_isLengthMinimal_iff.mpr h
  have hbdd : BddAbove ((fun σ => StringConstraints.exponentOfPeriodicity (evalWord σ e.lhs)) ''
      {σ | e.IsLengthMinimal σ}) := by
    refine ⟨(evalWord σ e.lhs).length, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    exact (StringConstraints.exponentOfPeriodicity_le_length _).trans
      (IsLengthMinimal.length_eq e hτ hσ).le
  exact ⟨Nat.sSup_mem ⟨_, σ, hσ, rfl⟩ hbdd, fun x hx => le_csSup hbdd hx⟩

-- With a nonerasing solution, `per_A(U = V)` is the greatest value of `per_A(σ(U))` over the
-- length-minimal solutions `σ`.
theorem isGreatest_letterExponentOfPeriodicity (h : ∃ σ, e.NonerasingSolution σ) :
    IsGreatest ((fun σ => StringConstraints.letterExponentOfPeriodicity (evalWord σ e.lhs)) ''
      {σ | e.IsLengthMinimal σ}) e.letterExponentOfPeriodicity := by
  obtain ⟨σ, hσ⟩ := e.exists_isLengthMinimal_iff.mpr h
  have hbdd : BddAbove
      ((fun σ => StringConstraints.letterExponentOfPeriodicity (evalWord σ e.lhs)) ''
        {σ | e.IsLengthMinimal σ}) := by
    refine ⟨(evalWord σ e.lhs).length, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    exact (StringConstraints.letterExponentOfPeriodicity_le_length _).trans
      (IsLengthMinimal.length_eq e hτ hσ).le
  exact ⟨Nat.sSup_mem ⟨_, σ, hσ, rfl⟩ hbdd, fun x hx => le_csSup hbdd hx⟩

-- Without a nonerasing solution there is no length-minimal solution, and `per(U = V)` is `0`.
theorem exponentOfPeriodicity_eq_zero (h : ¬∃ σ, e.NonerasingSolution σ) :
    e.exponentOfPeriodicity = 0 := by
  have he : {σ | e.IsLengthMinimal σ} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun σ hσ => h ⟨σ, hσ.solution⟩
  simp [exponentOfPeriodicity, he]

-- Without a nonerasing solution there is no length-minimal solution, and `per_A(U = V)` is `0`.
theorem letterExponentOfPeriodicity_eq_zero (h : ¬∃ σ, e.NonerasingSolution σ) :
    e.letterExponentOfPeriodicity = 0 := by
  have he : {σ | e.IsLengthMinimal σ} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun σ hσ => h ⟨σ, hσ.solution⟩
  simp [letterExponentOfPeriodicity, he]

end WordEq

end Cslib.AutomatedReasoning.StringConstraints
