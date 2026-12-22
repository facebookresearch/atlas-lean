/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Binary edges in graph-grammar rule products

An edge creator kills an already occupied edge. In particular, two insertions of the same loop
cannot fire consecutively, even though gluing their output link *sets* retains just one loop.
We compare the matrices on a unary example and calculate the corrected link factor for a fixed
pair of vertex matches on a finite directed graph. All rates and normalizations below are one.
-/

@[expose] public section

namespace GraphGrammarOperatorProduct

open Matrix

/-- The matrix creating a binary graph link has sole nonzero entry `1` from vacant to occupied;
it annihilates the occupied state. Rows and columns are ordered as vacant, occupied.

Sources: E. Mjolsness, doi:10.3389/fsysb.2022.898858, Eq. (19a). -/
def create : Matrix (Fin 2) (Fin 2) ℕ := !![0, 0; 1, 0]

/-- The matrix annihilating a binary graph link has sole nonzero entry `1` from occupied to
vacant; it annihilates the vacant state. Rows and columns are ordered as vacant, occupied.

Sources: E. Mjolsness, doi:10.3389/fsysb.2022.898858, Eq. (19a). -/
def annihilate : Matrix (Fin 2) (Fin 2) ℕ := !![0, 1; 0, 0]

/-- A binary graph link contributes the matrix `create ^ r.toNat * annihilate ^ l.toNat`,
where `l` and `r` record presence in the input and output link sets of the rule.

Sources: E. Mjolsness, doi:10.3389/fsysb.2022.898858, Eqs. (6) and (19a). -/
def linkFactor (l r : Bool) : Matrix (Fin 2) (Fin 2) ℕ :=
  create ^ r.toNat * annihilate ^ l.toNat

/-- For finite `V` of preserved rule vertices of one fixed label, let `L, R` be sets of input
and output loops, with no other edges. On a host with one occupied vertex of that label and
unit rate and normalization, the rule matrix is the falling factorial `(1)↓|V|` times the
binary creation matrix to power `|R|` times the annihilation matrix to power `|L|`. The factor
counts injective assignments. Rows are final and columns initial loop occupancy, zero or one.

Sources: E. Mjolsness, doi:10.3389/fsysb.2022.898858, Eqs. (5), (6), (19a), and (26). -/
def ruleMatrix {V : Type*} [Fintype V] (L R : Finset V) : Matrix (Fin 2) (Fin 2) ℕ :=
  (1 : ℕ).descFactorial (Fintype.card V) • (create ^ R.card * annihilate ^ L.card)

/-- For two unary vertex-preserving rules of the same fixed label with unit rate and
normalization on one occupied host vertex, sum the compound matrices over vertex overlaps.
The empty overlap gives the disjoint union. On the unique matched vertex the edge-maximal
common loop set is `H = R₁ ∩ L₂`; the input is `L₁ ∪ (L₂ ∖ H)` and the output `R₂ ∪ (R₁ ∖ H)`.
Both conventions on dangling edges coincide here, since the vertex is preserved.

Sources: E. Mjolsness, doi:10.3389/fsysb.2022.898858, Eqs. (33)–(35) and (48). -/
def overlapSum (L₁ R₁ L₂ R₂ : Finset (Fin 1)) : Matrix (Fin 2) (Fin 2) ℕ :=
  let H := R₁ ∩ L₂
  ruleMatrix (L₁.disjSum L₂) (R₁.disjSum R₂) + ruleMatrix (L₁ ∪ (L₂ \ H)) (R₂ ∪ (R₁ \ H))

/-- Starting with one loopless vertex, let both unit-rate, unit-normalization rules insert a
self-loop on that same preserved vertex. The loopless-to-looped entry of the sequential
product is zero, whereas that of the unguarded overlap sum is one; the matrices are unequal.
This counterexample to the displayed overlap sum with binary creation is derived here.

Sources: E. Mjolsness, doi:10.3389/fsysb.2022.898858, Eqs. (5), (6), (19a), (33)–(35), (48). -/
theorem loopInsertionTwice :
    let L : Finset (Fin 1) := ∅
    let R : Finset (Fin 1) := {0}
    (ruleMatrix L R * ruleMatrix L R) 1 0 = 0 ∧ overlapSum L R L R 1 0 = 1 ∧
      ruleMatrix L R * ruleMatrix L R ≠ overlapSum L R L R := by
  decide

/-- For two unary vertex-preserving rules of one label on a single occupied host vertex, with
unit rates and normalizations, the sequential matrix equals the overlap sum exactly when:
the first output avoids links newly created by the second; the second input avoids links
removed by the first; and each common output/input link occurs in the first input or second
output. The last condition excludes a transient loop that would still need a vacancy test.
This exact unary criterion is derived here using binary edges (loops permitted).

Sources: E. Mjolsness, doi:10.3389/fsysb.2022.898858, Eqs. (19a), (31), and (33)–(35). -/
theorem unary_product_eq_overlapSum_iff (L₁ R₁ L₂ R₂ : Finset (Fin 1)) :
    ruleMatrix L₂ R₂ * ruleMatrix L₁ R₁ = overlapSum L₁ R₁ L₂ R₂ ↔
      Disjoint R₁ (R₂ \ L₂) ∧ Disjoint L₂ (L₁ \ R₁) ∧ R₁ ∩ L₂ ⊆ L₁ ∪ R₂ := by
  revert L₁ R₁ L₂ R₂
  decide

/-- With a fixed compatible vertex match on finite `V`, input and output link sets `L, R`,
and unit rate and normalization, the grounded edge matrix has entry `(t,s)` equal to the
product over directed edge slots `e : V × V` of their binary matrix entries `(t e,s e)`.
Each slot is annihilated if in `L` and then created if in `R`. Loops are permitted. The
vertices are preserved, with no extra node factor; this is not a sum over vertex matches.

Sources: E. Mjolsness, doi:10.3389/fsysb.2022.898858, Eqs. (6), (19a), and (26). -/
def groundedEdgeMatrix {V : Type*} [Fintype V] [DecidableEq V] (L R : Finset (V × V)) :
    Matrix (V × V → Fin 2) (V × V → Fin 2) ℕ :=
  fun t s => ∏ e, linkFactor (decide (e ∈ L)) (decide (e ∈ R)) (t e) (s e)

private theorem binary_product : ∀ (a b c d : Bool) (s t : Fin 2),
    (linkFactor c d * linkFactor a b) t s =
      if (¬ (b = true ∧ d = true ∧ c = false)) ∧ (¬ (c = true ∧ a = true ∧ b = false)) ∧
        (b = true ∧ c = true ∧ a = false ∧ d = false → s = 0) then
        linkFactor (a || (c && !b)) (d || (b && !c)) t s else 0 := by
  decide

private theorem link_product {E : Type*} [DecidableEq E] (A B C D : Finset E) (e : E)
    (s t : Fin 2) :
    (linkFactor (decide (e ∈ C)) (decide (e ∈ D)) *
      linkFactor (decide (e ∈ A)) (decide (e ∈ B))) t s =
      if (e ∈ B → e ∉ D \ C) ∧ (e ∈ C → e ∉ A \ B) ∧
        (e ∈ (B ∩ C) \ (A ∪ D) → s = 0) then
        linkFactor (decide (e ∈ A ∪ (C \ B))) (decide (e ∈ D ∪ (B \ C))) t s else 0 := by
  rw [binary_product]
  by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> by_cases hc : e ∈ C <;>
    by_cases hd : e ∈ D <;> simp [ha, hb, hc, hd]

/-- Fix two compatible vertex matches on the same finite `V`, using binary directed edge
registers, unit rate and normalization, and preserved vertices. For initial and final edge
occupancies `s,t`, the matrix product entry equals that of the compound rule with input
`L₁ ∪ (L₂ ∖ R₁)` and output `R₂ ∪ (R₁ ∖ L₂)` when three tests hold. The first output must
avoid edges newly created by the second rule; the second input must avoid edges removed by
the first; and `s` must be vacant on transient edges in `R₁ ∩ L₂` outside `L₁ ∪ R₂`.
If any test fails the entry is zero. This guarded identity for grounded edges is derived here;
it does not assert the unrestricted sum over all graph matches.

Sources: E. Mjolsness, doi:10.3389/fsysb.2022.898858, Eqs. (6), (19a)–(19b), (31), (34). -/
theorem groundedEdgeMatrix_mul_apply {V : Type*} [Fintype V] [DecidableEq V]
    (L₁ R₁ L₂ R₂ : Finset (V × V)) (t s : V × V → Fin 2) :
    (groundedEdgeMatrix L₂ R₂ * groundedEdgeMatrix L₁ R₁) t s =
      if Disjoint R₁ (R₂ \ L₂) ∧ Disjoint L₂ (L₁ \ R₁) ∧
          (∀ e ∈ (R₁ ∩ L₂) \ (L₁ ∪ R₂), s e = 0) then
        groundedEdgeMatrix (L₁ ∪ (L₂ \ R₁)) (R₂ ∪ (R₁ \ L₂)) t s else 0 := by
  trans ∏ e : V × V,
    (linkFactor (decide (e ∈ L₂)) (decide (e ∈ R₂)) *
      linkFactor (decide (e ∈ L₁)) (decide (e ∈ R₁))) (t e) (s e)
  · rw [Matrix.mul_apply]
    simp only [groundedEdgeMatrix, ← Finset.prod_mul_distrib, Matrix.mul_apply]
    exact (Fintype.prod_sum (fun (e : V × V) (j : Fin 2) =>
      linkFactor (decide (e ∈ L₂)) (decide (e ∈ R₂)) (t e) j *
      linkFactor (decide (e ∈ L₁)) (decide (e ∈ R₁)) j (s e))).symm
  · simp_rw [link_product]
    rw [Fintype.prod_ite_zero]
    simp only [Finset.disjoint_left, forall_and, groundedEdgeMatrix]

/-- With fixed compatible vertex matches on finite `V`, unit rates and normalizations, and
preserved vertices, suppose the first output is disjoint from links newly created by the
second, the second input is disjoint from links removed by the first, and every common
output/input link lies in the first input or second output. Then the product of grounded
edge matrices equals the matrix with input `L₁ ∪ (L₂ ∖ R₁)` and output `R₂ ∪ (R₁ ∖ L₂)`
on every host edge state. The non-clashing identity is derived here.

Sources: E. Mjolsness, doi:10.3389/fsysb.2022.898858, Eqs. (6), (19a)–(19b), (31), (34). -/
theorem groundedEdgeMatrix_mul_of_nonclashing {V : Type*} [Fintype V] [DecidableEq V]
    (L₁ R₁ L₂ R₂ : Finset (V × V)) (hcreate : Disjoint R₁ (R₂ \ L₂))
    (hconsume : Disjoint L₂ (L₁ \ R₁)) (htransient : R₁ ∩ L₂ ⊆ L₁ ∪ R₂) :
    groundedEdgeMatrix L₂ R₂ * groundedEdgeMatrix L₁ R₁ =
      groundedEdgeMatrix (L₁ ∪ (L₂ \ R₁)) (R₂ ∪ (R₁ \ L₂)) := by
  ext t s
  rw [groundedEdgeMatrix_mul_apply, ite_eq_left]
  refine ⟨hcreate, hconsume, fun e he => ?_⟩
  exact False.elim ((Finset.mem_sdiff.mp he).2 (htransient (Finset.mem_sdiff.mp he).1))

end GraphGrammarOperatorProduct
