/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.CNF.Semantics
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Conjunctive normal form directly from a finite truth table -/

@[expose] public section

namespace Cslib.Logic.LegacyPL.CNF

/-- **Clause excluding one input row.** For a row of $n$ bits, take a disjunction of $n$
literals. Each literal uses its bit position as the variable and the opposite bit as polarity.
The resulting clause fails on that row and on no other row of width $n$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §2.2, Claim 2.14 and its proof, p. 46,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The proof rejects each false input row by one clause and bounds the number of binary
conjunction and disjunction symbols by $\ell 2^\ell$ for $\ell$ input bits. The
natural-indexed representation of the blocking clause, including the empty row, is defined
here. -/
def rejectRow {n : ℕ} (x : Fin n → Bool) : CNFClause :=
  List.ofFn fun i : Fin n => (i.val, !(x i))

private theorem row_sem {n : ℕ} (x : Fin n → Bool) (v : ℕ → Bool) :
    (rejectRow x).Satisfies v ↔ (fun i : Fin n => v i.val) ≠ x := by
  simp only [CNFClause.satisfies_def, rejectRow, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩ eq
    have h := congrFun eq i
    change v i.val = !(x i) at hi
    change v i.val = x i at h
    cases e : x i <;> simp_all
  · intro ne
    obtain ⟨i, hi⟩ : ∃ i : Fin n, v i.val ≠ x i := by
      by_contra! he
      exact ne (funext he)
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    change v i.val = !(x i)
    cases h : x i <;> cases hv : v i.val <;> simp_all

/-- **A conjunctive formula for a truth table.** Let $f$ assign an output bit to each row
of $n$ bits. Form a conjunction with one clause for each row where $f$ is false. In that
clause use each of the $n$ input variables once, with the polarity opposite to its bit in the
row. Empty disjunctions mean false and empty conjunctions mean true, also for $n=0$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §2.2, Claim 2.14 and its proof, p. 46,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The proof rejects each false input row by one clause and bounds the number of binary
conjunction and disjunction symbols by $\ell 2^\ell$ for $\ell$ input bits. The list
representation and both empty Boolean constants, including the nullary case, are specified
here. -/
noncomputable def truthTableCNF {n : ℕ} (f : (Fin n → Bool) → Bool) : CNF :=
  ((Finset.univ.filter fun x => f x = false).toList).map rejectRow

/-- **Truth-table synthesis without auxiliary variables.** For every Boolean function $f$ on
$n$ bits and every assignment $v$ of bits to the natural-numbered variables, the conjunction
built from the false rows is satisfied exactly when $f$ accepts the restriction of $v$ to
indices below $n$. No condition is imposed on $v$ at later indices.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §2.2, Claim 2.14 and its proof, p. 46,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The proof rejects each false input row by one clause and bounds the number of binary
conjunction and disjunction symbols by $\ell 2^\ell$ for $\ell$ input bits. Equivalence for a
valuation on all natural indices restricted to its first $n$ coordinates is proved here. -/
theorem truthTableCNF_satisfies {n : ℕ} (f : (Fin n → Bool) → Bool) (v : ℕ → Bool) :
    (truthTableCNF f).Satisfies v ↔ f (fun i : Fin n => v i.val) = true := by
  classical
  simp only [Satisfies, truthTableCNF, List.forall_mem_map, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_univ, true_and, row_sem]
  constructor
  · intro h
    by_contra! bad
    exact h _ (Bool.eq_false_iff.mpr bad) rfl
  · intro yes x hx eq
    rw [← eq, yes] at hx
    contradiction

/-- **The number and widths of truth-table clauses.** For a Boolean function of $n$ inputs,
let $t$ be the number of input rows where its value is false. Its false-row conjunction has
exactly $t$ clauses, all of width $n$, and $t\le 2^n$. Width counts literal occurrences.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §2.2, Claim 2.14 and its proof, p. 46,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The proof rejects each false input row by one clause and bounds the number of binary
conjunction and disjunction symbols by $\ell 2^\ell$ for $\ell$ input bits. The exact
false-row-dependent count and uniform list widths, including zero inputs, are proved here
rather than quoted as separate bounds. -/
theorem truthTableCNF_dimensions {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (truthTableCNF f).length = (Finset.univ.filter fun x => f x = false).card ∧
    (∀ c ∈ truthTableCNF f, c.length = n) ∧ (truthTableCNF f).length ≤ 2 ^ n := by
  classical
  refine ⟨by simp [truthTableCNF], ?_, ?_⟩
  · simp [truthTableCNF, rejectRow]
  · simpa [truthTableCNF, Fintype.card_pi_const] using
      (Finset.card_filter_le Finset.univ (fun x : Fin n → Bool => f x = false))

/-- **Connective bound in conjunctive normal form.** For any Boolean function of $n$ inputs,
the conjunction of its false-row clauses uses at most $n2^n$ binary conjunctions and
disjunctions. A list of $k$ subformulas requires $\max\{k-1,0\}$ binary connectives to join;
negative literal signs and the two empty Boolean constants are not charged.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §2.2, Claim 2.14 and its proof, p. 46,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The proof rejects each false input row by one clause and bounds the number of binary
conjunction and disjunction symbols by $\ell 2^\ell$ for $\ell$ input bits. The stated count
is proved here with binary connectives, free signs and empty constants, explicitly covering
$n=0$. -/
theorem truthTableCNF_connectives_le {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ((truthTableCNF f).map fun c => c.length - 1).sum + ((truthTableCNF f).length - 1) ≤
      n * 2 ^ n := by
  obtain ⟨_, widths, count⟩ := truthTableCNF_dimensions f
  have h {cs : List CNFClause} (hw : ∀ c ∈ cs, c.length = n) :
      (cs.map fun c => c.length - 1).sum = cs.length * (n - 1) := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rw [hw c (by simp), ih (fun x hx => hw x (by simp [hx]))]; omega
  rw [h widths]
  cases n with
  | zero => simp_all
  | succ k =>
    simp only [Nat.add_one_sub_one]
    calc
      _ ≤ (truthTableCNF f).length * k + (truthTableCNF f).length := by omega
      _ = (truthTableCNF f).length * (k+1) := (Nat.mul_succ ..).symm
      _ ≤ (k+1) * 2^(k+1) := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (k+1) count

end Cslib.Logic.LegacyPL.CNF
