/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Computability.Decidability.PolynomialInterpretationComparison
import MathlibExt.Logic.PolynomialInterpretation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Tests for encoded comparisons of polynomial interpretations

The example of Waldmann's *Automated Reasoning I* (Section 4.5, p. 117): the symbols $b$, $f$
and $g$ of arities $0$, $1$ and $3$ with $P_b = 3$, $P_f(X_1) = X_1^2$ and
$P_g(X_1, X_2, X_3) = X_1 + X_2 X_3$, and the term $g(f(b), f(x), y)$, whose polynomial is
$9 + X^2 Y$. Here $b$, $f$, $g$ are the symbols $f_{0,0}$, $f_{1,0}$, $f_{3,0}$ of the language
$\mathcal{L}$ of encoded comparisons, and $x$, $y$ are the variables $0$, $1$.
-/

namespace CSLibExtTest.Computability.Decidability.PolynomialInterpretationComparison

open Cslib.Decidability.PolynomialInterpretationComparison FirstOrder FirstOrder.Language
  MvPolynomial MathlibExt.Logic.PolynomialInterpretationWanted

local notation "𝓛" => FirstOrder.Language.mk (fun _ => ℕ) (fun _ => Empty)

/-- The map sending a list of term nodes $l$ to the encoded comparison with an empty table and the
node lists $l$ and $l$ is primitive recursive. -/
example : Primrec fun l : List TermNode => (⟨[], l, l⟩ : EncodedComparison) :=
  ((Primrec.of_equiv_symm (e := EncodedComparison.equivProd)).comp
    ((Primrec.const []).pair (Primrec.id.pair Primrec.id))).of_eq fun l => by simp

/-- The table giving $P_b = 3$, $P_f = X_1^2$ and $P_g = X_1 + X_2 X_3$. -/
private def table : List ((ℕ × ℕ) × List (List ℕ × ℕ)) :=
  [((0, 0), [([], 3)]), ((1, 0), [([2], 1)]), ((3, 0), [([1], 1), ([0, 1, 1], 1)])]

/-- The nodes of $g(f(b), f(x), y)$. -/
private def nodes : List TermNode :=
  [.app 0 0 [], .app 1 0 [0], .var 0, .app 1 0 [2], .var 1, .app 3 0 [1, 3, 4] ]

/-- The example as an encoded comparison, with the variable $x$ as its second term. -/
private def ex : EncodedComparison := ⟨table, nodes, [.var 0]⟩

/-- The node list of the example decodes to $g(f(b), f(x), y)$. -/
private lemma toTerm_nodes : toTerm nodes =
    .func (L := 𝓛) (l := 3) 0 ![.func (L := 𝓛) (l := 1) 0 ![.func (L := 𝓛) (l := 0) 0 ![] ],
      .func (L := 𝓛) (l := 1) 0 ![.var 0], .var 1] := by
  have h0 : termAt nodes 0 = .func (L := 𝓛) (l := 0) 0 ![] := by
    rw [termAt_of_getElem?_eq_app rfl]
    congr 1
    funext i
    exact i.elim0
  have h1 : termAt nodes 1 = .func (L := 𝓛) (l := 1) 0 ![termAt nodes 0] := by
    rw [termAt_of_getElem?_eq_app rfl]
    congr 1
    funext i
    fin_cases i
    simp
  have h3 : termAt nodes 3 = .func (L := 𝓛) (l := 1) 0 ![termAt nodes 2] := by
    rw [termAt_of_getElem?_eq_app rfl]
    congr 1
    funext i
    fin_cases i
    simp
  have h5 : termAt nodes 5 =
      .func (L := 𝓛) (l := 3) 0 ![termAt nodes 1, termAt nodes 3, termAt nodes 4] := by
    rw [termAt_of_getElem?_eq_app rfl]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [toTerm_def, show nodes.length - 1 = 5 from rfl, h5, h1, h3, h0,
    termAt_of_getElem?_eq_var (x := 0) rfl, termAt_of_getElem?_eq_var (k := 4) (x := 1) rfl]

/-- The empty node list denotes the variable $0$. -/
example : toTerm [] = Term.var (L := 𝓛) 0 := by
  rw [toTerm_def, termAt_of_getElem?_eq_none rfl]

/-- In the list whose only node is $f_{1,0}$ applied to node $0$, the argument names that node
itself, not an earlier one, and reads as the variable $0$: the list denotes $f_{1,0}$ applied to
the variable $0$. -/
example : toTerm [.app 1 0 [0] ] = .func (L := 𝓛) (l := 1) 0 ![.var 0] := by
  rw [toTerm_def, termAt_of_getElem?_eq_app rfl]
  congr 1
  funext i
  fin_cases i
  simp

/-- The table gives $f_{0,0}$ the polynomial $3$, $f_{1,0}$ the polynomial $X_1^2$ and
$f_{3,0}$ the polynomial $X_1 + X_2 X_3$. -/
private lemma symbolPoly_ex : ex.symbolPoly 0 0 = C 3 ∧ ex.symbolPoly 1 0 = X 0 ^ 2 ∧
    ex.symbolPoly 3 0 = X 0 + X 1 * X 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [EncodedComparison.symbolPoly_of_lookup_eq_some rfl] <;>
    simp [polyOf, Fin.prod_univ_succ]

/-- The symbol $f_{2,5}$, which has no entry in the table of the example, gets the polynomial
$1 + X_1 + X_2$. -/
example : ex.symbolPoly 2 5 = 1 + X 0 + X 1 := by
  rw [EncodedComparison.symbolPoly_of_lookup_eq_none rfl, Fin.sum_univ_two, add_assoc]

/-- Every indeterminate $X_i$ occurs with exponent at least $1$ in some monomial of the support of
$1 + X_1 + \cdots + X_{m+1}$. -/
private lemma occurs_default {m : ℕ} (i : Fin (m + 1)) :
    ∃ s ∈ (1 + ∑ k, X k : MvPolynomial (Fin (m + 1)) ℕ).support, 1 ≤ s i := by
  refine ⟨Finsupp.single i 1, ?_, by simp⟩
  simp [mem_support_iff, coeff_X, Finsupp.single_left_inj]

/-- The polynomial interpretation of $\mathcal{L}$ that gives every symbol the polynomial that the
example encoded comparison assigns to it. -/
private noncomputable def interp : PolynomialInterpretation 𝓛 where
  poly {n} j := ex.symbolPoly n j
  const_ge_one j := by
    by_cases hj : j = 0
    · subst hj
      refine ⟨3, by norm_num, ?_⟩
      rw [EncodedComparison.symbolPoly_of_lookup_eq_some rfl]
      simp [polyOf]
    · refine ⟨1, le_rfl, ?_⟩
      rw [EncodedComparison.symbolPoly_of_lookup_eq_none (by simp [ex, table, hj])]
      simp
  occurs {m} j i := by
    change ℕ at j
    by_cases hf : m = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hf
      refine ⟨Finsupp.single 0 2, ?_, by fin_cases i; simp⟩
      rw [EncodedComparison.symbolPoly_of_lookup_eq_some rfl]
      simp [polyOf, coeff_X_pow]
    by_cases hg : m = 2 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hg
      have hpoly : polyOf 3 [([1], 1), ([0, 1, 1], 1)] = X 0 + X 1 * X 2 := by
        simp [polyOf, Fin.prod_univ_succ]
      rw [EncodedComparison.symbolPoly_of_lookup_eq_some rfl, hpoly]
      fin_cases i
      · refine ⟨Finsupp.single 0 1, ?_, by simp⟩
        simp [mem_support_iff, coeff_X]
      all_goals
        refine ⟨Finsupp.single 1 1 + Finsupp.single 2 1, ?_, by simp⟩
        simp [mem_support_iff, coeff_X]
    rw [EncodedComparison.symbolPoly_of_lookup_eq_none (by simp [ex, table]; omega)]
    exact occurs_default i

/-- In the polynomial interpretation given by the table, the term $g(f(b), f(x), y)$ has the
polynomial $9 + X^2 Y$. -/
private lemma termPoly_nodes :
    (semantics interp).termPoly (toTerm nodes) = C 9 + X 0 ^ 2 * X 1 := by
  have hpoly : ∀ {n : ℕ} (j : ℕ), interp.poly (n := n) j = ex.symbolPoly n j := fun _ => rfl
  obtain ⟨hb, hf, hg⟩ := symbolPoly_ex
  rw [toTerm_nodes]
  simp [(semantics interp).termPoly_func, (semantics interp).termPoly_var, hpoly, hb, hf, hg]
  norm_num

/-- In the polynomial interpretation given by the table, $P_{g(f(b), f(x), y)} > P_x$. -/
example : (semantics interp).gt (toTerm nodes) (toTerm [.var 0]) := by
  have hx : toTerm [.var 0] = Term.var (L := 𝓛) 0 := by
    rw [toTerm_def, termAt_of_getElem?_eq_var rfl]
  rw [(semantics interp).gt_spec, termPoly_nodes, hx, (semantics interp).termPoly_var]
  intro a
  simp only [map_add, map_mul, map_pow, eval_C, eval_X, gt_iff_lt]
  have h0 := (a 0).pos
  have h1 := (a 1).pos
  nlinarith

/-- For an empty table and any two terms, some polynomial interpretation of $\mathcal{L}$ gives each
symbol the polynomial that the encoded comparison assigns to it, and all these polynomials have
total degree at most one. -/
example (l r : List TermNode) : ∃ I : PolynomialInterpretation 𝓛,
    (∀ (n : ℕ) (f : Language.Functions 𝓛 n),
      I.poly f = (⟨[], l, r⟩ : EncodedComparison).symbolPoly n f) ∧
    ∀ (n : ℕ) (f : Language.Functions 𝓛 n), (I.poly f).totalDegree ≤ 1 := by
  refine ⟨⟨fun {n} j => (⟨[], l, r⟩ : EncodedComparison).symbolPoly n j, fun j => ⟨1, le_rfl, ?_⟩,
    fun {m} j i => ?_⟩, fun _ _ => rfl, fun n j => ?_⟩
  · rw [EncodedComparison.symbolPoly_of_lookup_eq_none rfl]
    simp
  · rw [EncodedComparison.symbolPoly_of_lookup_eq_none rfl]
    exact occurs_default i
  · change ((⟨[], l, r⟩ : EncodedComparison).symbolPoly n j).totalDegree ≤ 1
    rw [EncodedComparison.symbolPoly_of_lookup_eq_none rfl]
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact totalDegree_finsetSum_le fun i _ => by simp

end CSLibExtTest.Computability.Decidability.PolynomialInterpretationComparison
