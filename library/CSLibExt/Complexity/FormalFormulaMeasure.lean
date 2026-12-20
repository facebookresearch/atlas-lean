/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFormula
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-! # Formal complexity measures on Boolean truth tables -/

@[expose] public section

namespace Cslib.Complexity

variable {n : ℕ}

local notation "Table" => (Fin n → Bool) → Bool

/-- **Formal complexity measure for Boolean formulas.**
For an input width $n$, a natural-valued function $\mu$ on the Boolean truth tables of width $n$
assigns at most one to each coordinate projection and to its complement. For any two tables,
the value on their pointwise conjunction and the value on their pointwise disjunction are each
at most the sum of their values. There is no complement-invariance condition.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §22.1, pp. 437–438, definition preceding Theorem 22.1: both literal
bounds are one and both gate bounds are additive. Here width zero is also allowed. -/
def IsFormalFormulaMeasure (μ : ((Fin n → Bool) → Bool) → ℕ) : Prop :=
  (∀ i, μ (fun x => x i) ≤ 1 ∧ μ (fun x => !(x i)) ≤ 1) ∧
  (∀ f g, μ (fun x => f x && g x) ≤ μ f + μ g) ∧
  (∀ f g, μ (fun x => f x || g x) ≤ μ f + μ g)

/-- **Leaf count of a Boolean formula tree.**
For a formula in $n$ inputs, each occurrence of a variable or a constant counts as one leaf.
Negation retains its child's count, and the binary connectives add their two children's counts.
Repeated occurrences are counted separately.

Source: Counting convention for Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §22.1, Theorem 22.1, pp. 437–438, on binary formulas with literal inputs.
This count also applies to trees with constant leaves and explicit unary negations. -/
def BooleanFormula.leafCount : BooleanFormula n → ℕ
  | .input _ | .const _ => 1
  | .not F => F.leafCount
  | .and F G | .or F G => F.leafCount + G.leafCount

/-- **Binary gate count of a Boolean formula tree.**
In a formula over $n$ inputs, count each occurrence of a conjunction or disjunction once.
Negations, variable leaves and constant leaves contribute nothing to this count.

Source: Gate-count convention for Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §22.1, pp. 437–438: gates have two inputs and subformulas are not shared.
Here unary negations can occur anywhere and are excluded from the binary count. -/
def BooleanFormula.binaryGateCount : BooleanFormula n → ℕ
  | .input _ | .const _ => 0
  | .not F => F.binaryGateCount
  | .and F G | .or F G => F.binaryGateCount + G.binaryGateCount + 1

/-- **Boolean formulas without constant leaves.**
A formula on $n$ Boolean inputs is constant-free when every leaf is a variable occurrence.
Both binary connectives are available, and a negation can occur at any node.

Source: Syntax chosen here for Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §22.1, pp. 437–438, which imposes the unit bound on literals.
This predicate excludes constant leaves without forbidding internal negations. -/
def BooleanFormula.ConstantFree : BooleanFormula n → Prop
  | .input _ => True
  | .const _ => False
  | .not F => F.ConstantFree
  | .and F G | .or F G => F.ConstantFree ∧ G.ConstantFree

/-- **Leaves and binary gates differ by one.**
For any $n$ and any Boolean formula tree on $n$ inputs, including trees with constant leaves or
unary negation, its leaf count equals one plus its count of binary conjunction and disjunction
gates. Both counts are by occurrence.

Source: Counting identity supplied here for the size convention in Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §22.1, pp. 437–438. The section discusses binary formula gates; the
identity here also covers constants and unary nodes. -/
theorem BooleanFormula.leafCount_eq_binaryGateCount_add_one (F : BooleanFormula n) :
    F.leafCount = F.binaryGateCount + 1 := by
  induction F with
  | input | const => rfl
  | not _ ih => exact ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp only [leafCount, binaryGateCount, ih₁, ih₂]; omega

/-- **Formal measures lower-bound the number of leaves.**
Fix a natural-valued measure on width-$n$ truth tables that is at most one on positive and
negative literals and subadditive for pointwise conjunction and disjunction. In any constant-free
formula tree on these inputs, both the computed table and its complement have measure at most
the number of leaves. Unary negations have no leaf cost. No equality between the two measures
is assumed.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §22.1, Theorem 22.1, p. 438: the measure bounds formula complexity from
below. Here size is made explicit as leaf count, one more than the binary gate count, and the
complementary bound is stated simultaneously for formulas with internal negations. -/
theorem IsFormalFormulaMeasure.le_leafCount {μ : Table → ℕ} (hμ : IsFormalFormulaMeasure μ)
    {F : BooleanFormula n} (hF : F.ConstantFree) :
    μ (fun x => F.eval x) ≤ F.leafCount ∧ μ (fun x => !(F.eval x)) ≤ F.leafCount := by
  obtain ⟨hlit, hAnd, hOr⟩ := hμ
  induction F with
  | input i => exact hlit i
  | const _ => exact hF.elim
  | not F ih =>
    obtain ⟨hp, hn⟩ := ih hF
    exact ⟨hn, by simpa [BooleanFormula.eval, BooleanFormula.leafCount] using hp⟩
  | and F G ihF ihG =>
    obtain ⟨fp, fn⟩ := ihF hF.1
    obtain ⟨gp, gn⟩ := ihG hF.2
    refine ⟨(hAnd _ _).trans (Nat.add_le_add fp gp), ?_⟩
    simpa only [BooleanFormula.eval, Bool.not_and, BooleanFormula.leafCount] using
      (hOr _ _).trans (Nat.add_le_add fn gn)
  | or F G ihF ihG =>
    obtain ⟨fp, fn⟩ := ihF hF.1
    obtain ⟨gp, gn⟩ := ihG hF.2
    refine ⟨(hOr _ _).trans (Nat.add_le_add fp gp), ?_⟩
    simpa only [BooleanFormula.eval, Bool.not_or, BooleanFormula.leafCount] using
      (hAnd _ _).trans (Nat.add_le_add fn gn)

-- Two bits select among g, not g, f XOR g, and not (f XOR g).
private def shift (f : Table) (t : Bool × Bool) (g : Table) : Table := fun x =>
  let h := if t.1 then f x ^^ g x else g x
  if t.2 then !h else h

private theorem shift_twice (f : Table) (t : Bool × Bool) (g : Table) :
    shift f t (shift f t g) = g := by
  funext x
  obtain ⟨a, b⟩ := t
  cases a <;> cases b <;> cases hf : f x <;> cases hg : g x <;> simp [shift, hf, hg]

private theorem cover {μ : Table → ℕ} (hμ : IsFormalFormulaMeasure μ) {f : Table} {c : ℕ}
    (hc : c ≤ μ f) (g : Table) : ∃ t, c ≤ 4 * μ (shift f t g) := by
  let h : Table := fun x => f x ^^ g x
  have he : f = fun x => ((!h x) && g x) || (h x && !(g x)) := by
    funext x
    cases hf : f x <;> cases hg : g x <;> simp [h, hf, hg]
  have hu := hμ.2.2 (fun x => (!h x) && g x) (fun x => h x && !(g x))
  rw [← he] at hu
  have h₀ := hμ.2.1 (fun x => !h x) g
  have h₁ := hμ.2.1 h (fun x => !g x)
  by_contra! hn
  have a := hn (false, false)
  have b := hn (false, true)
  have d := hn (true, false)
  have e := hn (true, true)
  change 4 * μ g < c at a
  change 4 * μ (fun x => !g x) < c at b
  change 4 * μ h < c at d
  change 4 * μ (fun x => !h x) < c at e
  omega

/-- **A quarter of all truth tables attain a quarter of a witnessed measure.**
Let $\mu$ assign natural numbers to Boolean functions on $n$ bits. Suppose both literals of
each coordinate have measure at most one and that $\mu$ is subadditive under pointwise AND
and OR. If some table $f$ satisfies $c\le\mu(f)$, at least one quarter of the uniformly
counted tables $g$ satisfy $4\mu(g)\ge c$. All tables, including constants, are counted;
complement invariance and independence of transformed tables are not hypotheses.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §22.1, Lemma 22.2, p. 438: a witness at a large threshold $c$ gives the
fraction $1/4$ at threshold $c/4$. Here $c$ is any natural number, including zero, $n$ may be
zero, and the two inequalities are expressed by integer multiplication, not rounded division. -/
theorem IsFormalFormulaMeasure.quarter_bound {μ : Table → ℕ} (hμ : IsFormalFormulaMeasure μ)
    {c : ℕ} {f : Table} (hc : c ≤ μ f) :
    Fintype.card ((Fin n → Bool) → Bool) ≤
      4 * Fintype.card {g : (Fin n → Bool) → Bool // c ≤ 4 * μ g} := by
  classical
  let Big := {g : (Fin n → Bool) → Bool // c ≤ 4 * μ g}
  let decode (p : (Bool × Bool) × Big) : Table := shift f p.1 p.2.val
  have surj : Function.Surjective decode := by
    intro g
    obtain ⟨t, ht⟩ := cover hμ hc g
    exact ⟨(t, ⟨shift f t g, ht⟩), shift_twice f t g⟩
  simpa only [Fintype.card_prod, Fintype.card_bool] using Fintype.card_le_of_surjective decode surj

end Cslib.Complexity
