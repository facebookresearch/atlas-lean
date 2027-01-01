/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Semantics
public import CSLibExt.Logics.Propositional.CNF.Restriction
public import CSLibExt.Combinatorics.RandomThreeSat
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting the models of a formula whose clauses pairwise contain complementary literals

When can satisfiability be decided by counting? Call a CNF formula a hitting formula when no clause
contains a variable with both signs and every two clauses at different positions contain a
complementary pair of literals. Then no assignment falsifies two of its clauses, and a clause $C$ on
$|C|$ distinct variables is falsified by exactly a fraction $2^{-|C|}$ of the assignments. So on $n$
variables the formula has exactly $\sum_C 2^{n - |C|}$ falsifying assignments and
$2^n - \sum_C 2^{n - |C|}$ models, and it is satisfiable exactly when $\sum_C 2^{-|C|} < 1$.

**Setting.** The formulas, satisfaction and satisfiability are those of `CNF`, `CNF.Satisfies` and
`CNFSat`: a clause is a list of pairs (variable, sign) and a formula is a list of clauses. An
assignment of the variables $0, \dots, n - 1$ is extended to all variables by false, as in the
random 3-SAT model of `RandomThreeSat`, and $|C|$ is the number of distinct variables of the clause
$C$, the size of its set of variables `CNFClause.vars`.

* `IsHitting`, `instDecidableIsHitting`: the variables are below $n$, no clause contains a variable
  with both signs, and every two clauses at different positions contain a complementary pair of
  literals.
* `card_falsifying`: a hitting formula on $n$ variables has exactly $\sum_C 2^{n - |C|}$ falsifying
  assignments.
* `card_models`: it has exactly $2^n - \sum_C 2^{n - |C|}$ models.
* `cnfSat_iff`: it is satisfiable exactly when $\sum_C 2^{-|C|} < 1$.

## References

* K. Iwama, *CNF-satisfiability test by counting and polynomial average time*, SIAM Journal on
  Computing 18 (1989).
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.HittingFormula

open Cslib.Logic.LegacyPL Finset
open CSLibExt.Combinatorics.RandomThreeSat (extendAssign)

/-- **A hitting formula on $n$ variables: the variables are below $n$, no clause contains a variable
with both signs and every two clauses at different positions contain a complementary pair of
literals.** A CNF formula $\varphi$ is a hitting formula on $n$ variables when every literal of
every clause has a variable below $n$, no clause contains a literal $(x, b)$ together with
$(x, \lnot b)$, and for all positions $i \ne j$ of $\varphi$ some literal $(x, b)$ of the clause at
position $i$ has $(x, \lnot b)$ in the clause at position $j$.

Source: the hitting formulas of K. Iwama, *CNF-satisfiability test by counting and polynomial
average time*, SIAM Journal on Computing 18 (1989), introduced here as notation. -/
def IsHitting (n : ℕ) (φ : CNF) : Prop :=
  (∀ C ∈ φ, ∀ l ∈ C, l.1 < n) ∧ (∀ C ∈ φ, ∀ l ∈ C, (l.1, !l.2) ∉ C) ∧
    ∀ p q : Fin φ.length, p ≠ q → ∃ l ∈ φ.get p, (l.1, !l.2) ∈ φ.get q

/-- **Whether a formula is a hitting formula on $n$ variables is decidable.** For every $n$ and
every CNF formula, the three conditions are checked over the finitely many literals and pairs of
positions.

Source: derived here. -/
instance instDecidableIsHitting (n : ℕ) (φ : CNF) : Decidable (IsHitting n φ) := by
  unfold IsHitting
  infer_instance

-- The values allowed for one variable by the falsification of a clause.
private theorem card_allowed (C : CNFClause) (hC : ∀ x : ℕ, ¬ ((x, true) ∈ C ∧ (x, false) ∈ C))
    (x : ℕ) :
    Fintype.card {b : Bool // ∀ l ∈ C, l.1 = x → b = !l.2} =
      if x ∈ C.vars then 1 else 2 := by
  split_ifs with hx
  · obtain ⟨s, hl⟩ := CNFClause.mem_vars.1 hx
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨!s, fun l hlC hly => ?_⟩, fun ⟨b, hb⟩ => Subtype.ext (hb _ hl rfl)⟩
    obtain ⟨z, t⟩ := l
    simp only at hly
    subst hly
    cases s <;> cases t
    · rfl
    · exact absurd ⟨hlC, hl⟩ (hC z)
    · exact absurd ⟨hl, hlC⟩ (hC z)
    · rfl
  · have hall : ∀ b : Bool, ∀ l ∈ C, l.1 = x → b = !l.2 := fun b l hl hlx =>
      absurd (CNFClause.mem_vars.2 ⟨l.2, hlx ▸ hl⟩) hx
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hall), Fintype.card_bool]

-- The variables below `n` of a clause whose variables are all below `n`.
private theorem card_vars (n : ℕ) (L : Finset ℕ) (hL : ∀ x ∈ L, x < n) :
    #(univ.filter fun x : Fin n => x.val ∈ L) = L.card := by
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext y
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy => ⟨⟨y, hL y hy⟩, hy, rfl⟩⟩

-- An assignment falsifies a clause exactly when it gives each literal the other sign.
private theorem not_satisfies_iff {n : ℕ} (C : CNFClause) (hn : ∀ l ∈ C, l.1 < n)
    (v : Fin n → Bool) :
    ¬ CNFClause.Satisfies (extendAssign v) C ↔
      ∀ x : Fin n, ∀ l ∈ C, l.1 = x.val → v x = !l.2 := by
  simp only [CNFClause.satisfies_def, not_exists, not_and]
  constructor
  · intro h x l hl hlx
    have := h l hl
    rw [hlx] at this
    simp only [extendAssign, x.isLt, ↓reduceDIte, Fin.eta] at this
    cases hv : v x <;> cases hb : l.2 <;> simp_all
  · intro h l hl hv
    have := h ⟨l.1, hn l hl⟩ l hl rfl
    simp only [extendAssign, hn l hl, ↓reduceDIte] at hv
    rw [this] at hv
    cases hb : l.2 <;> simp_all

-- The number of assignments that falsify one clause.
private theorem card_falsify_clause {n : ℕ} (C : CNFClause) (hn : ∀ l ∈ C, l.1 < n)
    (hC : ∀ x : ℕ, ¬ ((x, true) ∈ C ∧ (x, false) ∈ C)) :
    Nat.card {v : Fin n → Bool // ¬ CNFClause.Satisfies (extendAssign v) C} =
      2 ^ (n - C.vars.card) := by
  classical
  rw [Nat.card_congr ((Equiv.subtypeEquivRight fun v => not_satisfies_iff C hn v).trans
    (Equiv.subtypePiEquivPi
      (p := fun (x : Fin n) (b : Bool) => ∀ l ∈ C, l.1 = x.val → b = !l.2))),
    Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [card_allowed C hC]
  rw [prod_ite, prod_const_one, prod_const, one_mul]
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun x : Fin n => x.val ∈ C.vars)
  rw [card_vars n _ fun x hx => by
    obtain ⟨b, hb⟩ := CNFClause.mem_vars.1 hx
    exact hn _ hb] at h1
  rw [card_univ, Fintype.card_fin] at h1
  congr 1
  omega

/-- **A CNF formula on $n$ variables in which no clause contains a variable with both signs and
every two clauses at different positions contain a complementary pair of literals has exactly
$\sum_C 2^{n - |C|}$ falsifying assignments.** For a hitting formula $\varphi$ on $n$ variables, the
number of assignments $v : \{0, \dots, n - 1\} \to \{\mathrm{false}, \mathrm{true}\}$ whose
extension by false does not satisfy $\varphi$ is the sum over the positions of $\varphi$ of
$2^{n - |C|}$, where $|C|$ is the number of distinct variables of the clause $C$ at that position.

Source: in substance, K. Iwama, *CNF-satisfiability test by counting and polynomial average
time*, SIAM Journal on Computing 18 (1989). Derived here: this statement. -/
theorem card_falsifying {n : ℕ} {φ : CNF} (h : IsHitting n φ) :
    Nat.card {v : Fin n → Bool // ¬ CNF.Satisfies (extendAssign v) φ} =
      ∑ j : Fin φ.length, 2 ^ (n - (φ.get j).vars.card) := by
  classical
  obtain ⟨hn, hC', hclash⟩ := h
  have hC : ∀ C ∈ φ, ∀ x : ℕ, ¬ ((x, true) ∈ C ∧ (x, false) ∈ C) :=
    fun C hCφ x ⟨h1, h2⟩ => hC' C hCφ (x, true) h1 h2
  have hset : (univ.filter fun v : Fin n → Bool => ¬ CNF.Satisfies (extendAssign v) φ) =
      univ.biUnion fun j : Fin φ.length =>
        univ.filter fun v => ¬ CNFClause.Satisfies (extendAssign v) (φ.get j) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, CNF.satisfies_def, not_forall,
      exists_prop]
    constructor
    · rintro ⟨C, hCφ, hv⟩
      obtain ⟨j, rfl⟩ := List.get_of_mem hCφ
      exact ⟨j, hv⟩
    · rintro ⟨j, hv⟩
      exact ⟨φ.get j, List.get_mem φ j, hv⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset, card_biUnion]
  · refine sum_congr rfl fun j _ => ?_
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_falsify_clause _ (hn _ (List.get_mem φ j)) (hC _ (List.get_mem φ j))
  · intro j _ j' _ hjj'
    rw [Function.onFun, disjoint_left]
    intro v hv hv'
    simp only [mem_filter, mem_univ, true_and] at hv hv'
    obtain ⟨⟨x, b⟩, hxb, hxb'⟩ := hclash j j' hjj'
    have hx : x < n := hn _ (List.get_mem φ j) _ hxb
    have e1 := (not_satisfies_iff _ (hn _ (List.get_mem φ j)) v).1 hv ⟨x, hx⟩ _ hxb rfl
    have e2 := (not_satisfies_iff _ (hn _ (List.get_mem φ j')) v).1 hv' ⟨x, hx⟩ _ hxb' rfl
    rw [e1] at e2
    cases b <;> simp at e2

/-- **A CNF formula on $n$ variables in which no clause contains a variable with both signs and
every two clauses at different positions contain a complementary pair of literals has exactly
$2^n - \sum_C 2^{n - |C|}$ models.** For a hitting formula $\varphi$ on $n$ variables, the number of
assignments of the variables $0, \dots, n - 1$ whose extension by false satisfies $\varphi$, plus
$\sum_C 2^{n - |C|}$, is $2^n$.

Source: in substance, K. Iwama, *CNF-satisfiability test by counting and polynomial average
time*, SIAM Journal on Computing 18 (1989). Derived here: this statement. -/
theorem card_models {n : ℕ} {φ : CNF} (h : IsHitting n φ) :
    Nat.card {v : Fin n → Bool // CNF.Satisfies (extendAssign v) φ} +
      ∑ j : Fin φ.length, 2 ^ (n - (φ.get j).vars.card) = 2 ^ n := by
  classical
  rw [← card_falsifying h, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have := Fintype.card_subtype_le fun v : Fin n → Bool => CNF.Satisfies (extendAssign v) φ
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  omega

-- Satisfiability through assignments of the variables below `n`.
private theorem cnfSat_iff_exists {n : ℕ} {φ : CNF} (hn : ∀ C ∈ φ, ∀ l ∈ C, l.1 < n) :
    CNFSat φ ↔ ∃ v : Fin n → Bool, CNF.Satisfies (extendAssign v) φ := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun x => w x.val, fun C hC => ?_⟩
    obtain ⟨x, b, hxb, hx⟩ := hw C hC
    refine ⟨(x, b), hxb, ?_⟩
    simp only [CNFLiteral.satisfies_def, extendAssign, hn C hC _ hxb, ↓reduceDIte]
    exact hx
  · rintro ⟨v, hv⟩
    refine ⟨extendAssign v, fun C hC => ?_⟩
    obtain ⟨⟨x, b⟩, hxb, hx⟩ := hv C hC
    exact ⟨x, b, hxb, hx⟩

/-- **A CNF formula on $n$ variables in which no clause contains a variable with both signs and
every two clauses at different positions contain a complementary pair of literals is satisfiable
exactly when $\sum_C 2^{-|C|} < 1$.** For a hitting formula $\varphi$ on $n$ variables, some
assignment of all variables satisfies $\varphi$ if and only if the sum over the positions of
$\varphi$ of $(1/2)^{|C|}$ is less than $1$.

Source: in substance, K. Iwama, *CNF-satisfiability test by counting and polynomial average
time*, SIAM Journal on Computing 18 (1989). Derived here: this statement. -/
theorem cnfSat_iff {n : ℕ} {φ : CNF} (h : IsHitting n φ) :
    CNFSat φ ↔ ∑ j : Fin φ.length, (1 / 2 : ℝ) ^ (φ.get j).vars.card < 1 := by
  classical
  have hm := card_models h
  have hk : ∀ j : Fin φ.length, (φ.get j).vars.card ≤ n := fun j => by
    calc _ ≤ (range n).card := card_le_card fun x hx => by
          obtain ⟨b, hb⟩ := CNFClause.mem_vars.1 hx
          exact mem_range.2 (h.1 _ (List.get_mem φ j) _ hb)
      _ = n := card_range n
  have hsum : (∑ j : Fin φ.length, (2 : ℝ) ^ (n - (φ.get j).vars.card)) =
      2 ^ n * ∑ j : Fin φ.length, (1 / 2 : ℝ) ^ (φ.get j).vars.card := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [one_div, inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add,
      Nat.sub_add_cancel (hk j)]
  have hpos : (∃ v : Fin n → Bool, CNF.Satisfies (extendAssign v) φ) ↔
      0 < Nat.card {v : Fin n → Bool // CNF.Satisfies (extendAssign v) φ} := by
    rw [Nat.card_pos_iff]
    exact ⟨fun ⟨v, hv⟩ => ⟨⟨⟨v, hv⟩⟩, inferInstance⟩, fun ⟨⟨⟨v, hv⟩⟩, _⟩ => ⟨v, hv⟩⟩
  have h1 : 0 < Nat.card {v : Fin n → Bool // CNF.Satisfies (extendAssign v) φ} ↔
      ∑ j : Fin φ.length, 2 ^ (n - (φ.get j).vars.card) < 2 ^ n := by
    omega
  rw [cnfSat_iff_exists h.1, hpos, h1, ← Nat.cast_lt (α := ℝ)]
  push_cast
  rw [hsum, mul_lt_iff_lt_one_right (by positivity)]

end Cslib.Algorithms.SAT.HittingFormula
