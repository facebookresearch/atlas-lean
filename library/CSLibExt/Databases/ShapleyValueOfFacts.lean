/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyValueFormula
public import MathlibExt.GameTheory.SimpleGame

/-!
# The Shapley value of a database fact

Livshits, Bertossi, Kimelfeld and Sebag measure the contribution of a fact of a database to the
result of a query by a Shapley value. A database `D` over a schema is a finite set of facts,
split into exogenous facts `D_x`, taken as given, and endogenous facts `D_n`, with
`D = D_x ∪ D_n`. A numerical query `α` maps databases to real numbers. The endogenous facts are
the players of the cooperative game whose worth function is `v(E) = α(E ∪ D_x) − α(D_x)` for
`E ⊆ D_n` (`factGame`), and the Shapley value `Shapley(D, α, f)` of an endogenous fact `f` is the
value of `f` in this game given by Shapley's formula (`factShapleyValue`). A Boolean query `q` is
read as the numerical query with values `0` and `1` (`booleanQueryValue`).

Facts are the elements of an arbitrary type `F`, and databases are finite sets of facts; for a
relational schema, `F` is the type of its facts `R(c₁, …, c_k)` with `k` the arity of `R`.

## Main results

* `factGame_booleanQueryValue_isSimple`: for a monotone Boolean query `q` with `D_x ⊭ q` and
  `D ⊨ q`, the game is simple (`{0, 1}`-valued, with `v(D_n) = 1`) and monotone, so the Shapley
  value of a fact is its Shapley–Shubik index.
* `factGame_isEmpty_marginal`, `factShapleyValue_isEmpty`: for the non-monotone query
  "`R` is empty", with the single endogenous fact `R(a)` and no exogenous facts, the marginal
  contribution of `R(a)`, and hence its Shapley value, is `-1`.

## References

* E. Livshits, L. Bertossi, B. Kimelfeld and M. Sebag, *The Shapley value of tuples in query
  answering*, Logical Methods in Computer Science 17(3) (2021) 22; conference version ICDT 2020;
  arXiv:1904.08679, Section 2 (formula (2.3)) and Definition 3.1.
-/

@[expose] public section

namespace Cslib.Databases.ShapleyValueOfFacts

open Finset MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.SimpleGame

variable {F : Type*} [DecidableEq F]

open Classical in
/-- **The game of a numerical query on the endogenous facts.** For a numerical query `α`, which
maps each database (a finite set of facts) to a real number, exogenous facts `D_x` and
endogenous facts `D_n`, the cooperative game whose players are the endogenous facts and whose
worth function is `v(E) = α(E ∪ D_x) − α(D_x)` for `E ⊆ D_n`.

Source: E. Livshits, L. Bertossi, B. Kimelfeld and M. Sebag, *The Shapley value of tuples in
query answering*, Logical Methods in Computer Science 17(3) (2021) 22, Definition 3.1. -/
noncomputable def factGame (α : Finset F → ℝ) (Dx Dn : Finset F) : CoopGame Dn where
  charFun S := α ((univ.filter (· ∈ S)).image Subtype.val ∪ Dx) - α Dx
  empty := by simp

/-- **Shapley value of a database fact.** Let `α` be a numerical query, which maps each database
(a finite set of facts) to a real number, and let `D = D_x ∪ D_n` be a database split into
exogenous facts `D_x` and endogenous facts `D_n`. Consider the cooperative game whose players are
the endogenous facts and whose worth function is `v(E) = α(E ∪ D_x) − α(D_x)` for `E ⊆ D_n`
(`factGame`). The Shapley value `Shapley(D, α, f)` of an endogenous fact `f` for `α` is the value
of player `f` in this game given by Shapley's formula (`shapleyFormula`),
$$\mathrm{Shapley}(D, \alpha, f) = \sum_{f \in S \subseteq D_n}
  \frac{(|S| - 1)!\,(|D_n| - |S|)!}{|D_n|!}\,\bigl(v(S) - v(S \setminus \{f\})\bigr),$$
which is the source's formula (2.3) with `B = S \ {f}`. A Boolean query is read as the numerical
query with values `0` and `1` (`booleanQueryValue`). The definition does not need `D_x` and `D_n`
to be disjoint.

Source: E. Livshits, L. Bertossi, B. Kimelfeld and M. Sebag, *The Shapley value of tuples in
query answering*, Logical Methods in Computer Science 17(3) (2021) 22, Section 2
(formula (2.3)) and Definition 3.1. -/
noncomputable def factShapleyValue (α : Finset F → ℝ) (Dx Dn : Finset F) (f : Dn) : ℝ :=
  shapleyFormula (factGame α Dx Dn) f

open Classical in
/-- **A Boolean query as a numerical query.** A Boolean query `q`, a property of databases (finite
sets of facts), is read as the numerical query with value `1` on the databases that satisfy `q`
and `0` on the others.

Source: E. Livshits, L. Bertossi, B. Kimelfeld and M. Sebag, *The Shapley value of tuples in
query answering*, Logical Methods in Computer Science 17(3) (2021) 22, Section 2 (a Boolean
query `q` identified with `count[q]`). -/
noncomputable def booleanQueryValue (q : Finset F → Prop) (D : Finset F) : ℝ :=
  if q D then 1 else 0

open Classical in
/-- **Boolean games of monotone queries are simple.** Let `q` be a monotone Boolean query, read as
a numerical query with values `0` and `1`, and let `D = D_x ∪ D_n` be a database with
exogenous facts `D_x` and endogenous facts `D_n` such that `D_x` does not satisfy `q` and `D`
satisfies `q`. Then the game of `q` on the endogenous facts is a simple game: every coalition is
worth `0` or `1`, the empty coalition is worth `0` and the coalition of all endogenous facts is
worth `1`; and it is monotone. The Shapley value of an endogenous fact is then its Shapley–Shubik
index.

Source: E. Livshits, L. Bertossi, B. Kimelfeld and M. Sebag, *The Shapley value of tuples in
query answering*, Logical Methods in Computer Science 17(3) (2021) 22, the remark after
Definition 3.1. -/
theorem factGame_booleanQueryValue_isSimple {q : Finset F → Prop} (hq : Monotone q)
    {Dx Dn : Finset F} (hx : ¬ q Dx) (hD : q (Dx ∪ Dn)) :
    IsSimple (factGame (booleanQueryValue q) Dx Dn) ∧
      Monotone (factGame (booleanQueryValue q) Dx Dn).charFun := by
  refine ⟨⟨fun S => ?_, ?_⟩, fun S T hST => ?_⟩
  · simp only [factGame, booleanQueryValue, hx, ite_false, sub_zero]
    split_ifs <;> simp
  · simp only [factGame, booleanQueryValue, hx, ite_false, sub_zero]
    simpa [union_comm] using hD
  · simp only [factGame, booleanQueryValue, hx, ite_false, sub_zero]
    have hsub : (univ.filter (· ∈ S)).image Subtype.val ∪ Dx ⊆
        (univ.filter (· ∈ T)).image Subtype.val ∪ Dx := by
      intro x hx'
      simp only [mem_union, mem_image, mem_filter, mem_univ, true_and] at hx' ⊢
      rcases hx' with ⟨y, hy, rfl⟩ | hx'
      · exact Or.inl ⟨y, hST hy, rfl⟩
      · exact Or.inr hx'
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact absurd (hq hsub h₁) h₂
    · exact zero_le_one
    · exact le_rfl

/-- **A negative marginal contribution.** For a fact `a` of a relation `R`, given by the
predicate `R` on facts, let `q` be the Boolean query "`R` is empty", which is not monotone.
With the single endogenous fact `a` and no exogenous facts, the marginal contribution
`v({a}) − v(∅)` of `a` in the game of `q` is `-1`.

This example illustrates the game of Livshits, Bertossi, Kimelfeld and Sebag, *The Shapley value
of tuples in query answering*, Logical Methods in Computer Science 17(3) (2021) 22,
Definition 3.1, for a non-monotone query. -/
theorem factGame_isEmpty_marginal (R : F → Prop) {a : F} (ha : R a) :
    (factGame (booleanQueryValue fun D => ∀ g ∈ D, ¬ R g) ∅ {a}).charFun
        {⟨a, mem_singleton_self a⟩} -
      (factGame (booleanQueryValue fun D => ∀ g ∈ D, ¬ R g) ∅ {a}).charFun ∅ = -1 := by
  rw [(factGame _ ∅ {a}).empty]
  simp only [factGame, booleanQueryValue, union_empty, notMem_empty, IsEmpty.forall_iff,
    implies_true, ite_true]
  split_ifs with h
  · refine absurd ha (h a ?_)
    simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
    exact Or.inl ⟨_, Set.mem_singleton _, rfl⟩
  · norm_num

/-- **A negative Shapley value.** For a fact `a` of a relation `R`, given by the predicate `R` on
facts, let `q` be the Boolean query "`R` is empty", which is not monotone. With the single
endogenous fact `a` and no exogenous facts, the Shapley value of `a` for `q` is `-1`, its
marginal contribution.

This example illustrates the Shapley value of Livshits, Bertossi, Kimelfeld and Sebag, *The
Shapley value of tuples in query answering*, Logical Methods in Computer Science 17(3) (2021) 22,
Definition 3.1, for a non-monotone query. -/
theorem factShapleyValue_isEmpty (R : F → Prop) {a : F} (ha : R a) :
    factShapleyValue (booleanQueryValue fun D => ∀ g ∈ D, ¬ R g) ∅ {a}
      ⟨a, mem_singleton_self a⟩ = -1 := by
  classical
  have hcard : Fintype.card ({a} : Finset F) = 1 := by simp
  have huniv : (univ.filter fun S : Finset ({a} : Finset F) => ⟨a, mem_singleton_self a⟩ ∈ S) =
      {{⟨a, mem_singleton_self a⟩}} := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      ext x
      have hx : x = ⟨a, mem_singleton_self a⟩ := Subsingleton.elim _ _
      simp [hx, h]
    · rintro rfl
      exact mem_singleton_self _
  rw [factShapleyValue, shapleyFormula_apply, huniv, sum_singleton, hcard, card_singleton,
    erase_singleton, coe_empty]
  have hw : shapleyWeight 1 1 = 1 := by simp [shapleyWeight]
  rw [hw, one_mul, coe_singleton]
  exact factGame_isEmpty_marginal R ha

end Cslib.Databases.ShapleyValueOfFacts
