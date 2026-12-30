/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.Functional

/-!
# The table of functionals

For each of the `40` dominant weights below `2 (ω₁ + ω₈)`, a product of forms of this weight and a
pair of extremal vectors on which its value is a nonzero integer.
-/

@[expose] public section

open Module Set Function
open MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory

attribute [local instance 100] LieRing.ofAssociativeRing
-- The enveloping algebra acts on tensor products through the Lie bracket, not on the left factor.
attribute [-instance] IsScalarTower.to_smulCommClass IsScalarTower.to_smulCommClass'

namespace MathlibExt.Algebra.Lie.E8TensorSquare

/-- Entries 1 to 5 of the table. -/
def table0 : List (List Factor × Q × Q × Q × Q) := [
    ([.kap 3 1, .kap 5 2, .kap 0 4],
      ![-2, -1, -3, -4, -3, -2, -1, 0], ![-1, 0, -1, -1, -1, -1, -1, 0],
      ![2, 1, 3, 4, 3, 2, 1, 0], ![1, 0, 1, 1, 1, 1, 1, 0]),
    ([.frm (.w 1) ![.br 2 3], .kap 1 5, .kap 4 0],
      ![-1, -2, -2, -4, -3, -2, -2, 0], ![0, 0, 0, 0, 0, 0, 0, 1],
      ![1, 2, 2, 4, 3, 2, 2, 0], ![2, 3, 4, 6, 5, 4, 3, 1]),
    ([.frm .f1 ![.one 0, .one 4], .kap 3 2, .kap 1 5],
      ![1, 2, 2, 2, 1, 1, 0, 0], ![1, 2, 2, 3, 2, 1, 0, 0],
      ![1, 0, 1, 2, 2, 2, 2, 1], ![1, 1, 2, 3, 3, 2, 2, 1]),
    ([.frm (.w 2) ![.one 0, .one 3], .kap 1 5, .kap 4 2],
      ![1, 2, 2, 3, 3, 2, 2, 2], ![1, 2, 2, 3, 3, 2, 1, 1],
      ![1, 1, 2, 3, 2, 2, 2, 0], ![1, 1, 2, 3, 2, 2, 1, 0]),
    ([.frm (.w 1) ![.one 1], .frm (.w 1) ![.one 3], .kap 5 0, .kap 4 2],
      ![1, 2, 2, 4, 3, 2, 2, 2], ![-1, -1, -2, -2, -2, -2, -1, 0],
      ![3, 4, 6, 8, 7, 6, 4, 2], ![1, 1, 2, 2, 2, 2, 1, 0])]

set_option maxRecDepth 100000 in
private theorem table0_isWitness : ∀ e ∈ table0, IsWitness e := by decide +kernel

/-- Entries 6 to 10 of the table. -/
def table1 : List (List Factor × Q × Q × Q × Q) := [
    ([.frm .f2 ![.br 5 2, .one 1, .one 4], .kap 3 0],
      ![2, 2, 3, 4, 3, 1, 1, 1], ![2, 2, 3, 4, 3, 2, 2, 1],
      ![1, 3, 3, 5, 4, 4, 2, 1], ![0, 1, 1, 2, 2, 2, 1, 0]),
    ([.frm .f1 ![.br 4 2, .one 3], .frm (.w 1) ![.one 1], .kap 5 0],
      ![1, 2, 2, 4, 4, 4, 3, 2], ![1, 2, 2, 3, 3, 3, 2, 1],
      ![3, 3, 5, 7, 5, 3, 2, 1], ![1, 1, 2, 2, 1, 0, 0, 0]),
    ([.frm (.w 3) ![.br 2 5, .one 3, .one 1], .kap 4 0],
      ![2, 4, 4, 7, 6, 4, 2, 1], ![1, 2, 2, 3, 3, 2, 1, 0],
      ![2, 2, 4, 5, 4, 4, 3, 2], ![1, 1, 2, 3, 2, 2, 2, 1]),
    ([.frm (.w 2) ![.br 2 5, .one 3], .frm (.w 1) ![.one 0], .kap 1 4],
      ![1, 2, 2, 4, 3, 3, 3, 2], ![1, 1, 1, 2, 1, 1, 1, 1],
      ![3, 4, 6, 8, 7, 5, 3, 1], ![1, 2, 3, 4, 4, 3, 2, 1]),
    ([.frm (.w 1) ![.br 2 5], .frm (.w 1) ![.one 0], .frm (.w 1) ![.one 4], .kap 3 1],
      ![3, 3, 5, 6, 5, 4, 3, 2], ![2, 2, 3, 4, 3, 2, 1, 1],
      ![1, 3, 3, 6, 5, 4, 3, 2], ![0, 1, 1, 2, 2, 2, 2, 1])]

set_option maxRecDepth 100000 in
private theorem table1_isWitness : ∀ e ∈ table1, IsWitness e := by decide +kernel

/-- Entries 11 to 15 of the table. -/
def table2 : List (List Factor × Q × Q × Q × Q) := [
    ([.frm .f3 ![.one 5, .one 0, .one 2, .one 4], .kap 1 3],
      ![2, 3, 4, 6, 5, 4, 2, 2], ![2, 2, 3, 4, 3, 2, 1, 1],
      ![1, 2, 3, 4, 3, 2, 2, 0], ![2, 3, 4, 6, 5, 4, 3, 1]),
    ([.frm .f1 ![.one 1, .one 4], .frm .f1 ![.one 2, .one 5], .kap 3 0],
      ![2, 3, 5, 6, 5, 4, 2, 1], ![2, 3, 4, 6, 5, 4, 2, 1],
      ![2, 2, 2, 4, 3, 2, 2, 1], ![2, 2, 3, 4, 3, 2, 2, 1]),
    ([.frm .f2 ![.one 5, .one 2, .one 1], .frm (.w 1) ![.one 3], .kap 0 4],
      ![1, 3, 2, 5, 4, 3, 2, 1], ![1, 3, 3, 5, 4, 3, 2, 1],
      ![3, 3, 5, 6, 5, 4, 3, 2], ![2, 2, 4, 5, 4, 3, 2, 1]),
    ([.frm .f1 ![.one 2, .one 5], .frm (.w 2) ![.one 0, .one 4], .kap 1 3],
      ![2, 4, 4, 7, 6, 5, 3, 2], ![2, 3, 4, 6, 5, 4, 2, 1],
      ![2, 2, 4, 5, 4, 3, 3, 1], ![2, 2, 3, 4, 3, 2, 2, 1]),
    ([.frm .f1 ![.one 5, .one 2], .frm (.w 1) ![.one 0], .frm (.w 1) ![.one 4], .kap 1 3],
      ![2, 3, 5, 7, 6, 4, 3, 2], ![2, 2, 4, 5, 4, 3, 2, 1],
      ![2, 3, 3, 5, 4, 4, 3, 2], ![2, 3, 3, 5, 4, 3, 2, 1])]

set_option maxRecDepth 100000 in
private theorem table2_isWitness : ∀ e ∈ table2, IsWitness e := by decide +kernel

/-- Entries 16 to 20 of the table. -/
def table3 : List (List Factor × Q × Q × Q × Q) := [
    ([.frm (.w 4) ![.one 4, .one 2, .one 1, .one 5], .kap 0 3],
      ![2, 3, 4, 6, 5, 4, 2, 0], ![2, 3, 4, 6, 5, 4, 2, 1],
      ![2, 3, 4, 6, 5, 3, 3, 2], ![2, 3, 4, 6, 5, 4, 3, 2]),
    ([.frm (.w 3) ![.one 5, .one 4, .one 1], .frm (.w 1) ![.one 2], .kap 3 0],
      ![1, 3, 3, 5, 4, 3, 2, 2], ![2, 3, 4, 6, 5, 4, 3, 2],
      ![3, 3, 5, 7, 6, 5, 3, 1], ![2, 3, 4, 6, 5, 4, 3, 1]),
    ([.frm .f1 ![.br 2 4, .one 1], .frm .f2 ![.one 3, .one 0, .one 5]],
      ![3, 4, 5, 8, 6, 5, 4, 2], ![2, 2, 3, 5, 4, 3, 2, 1],
      ![2, 4, 5, 7, 6, 4, 2, 1], ![2, 3, 4, 5, 4, 3, 2, 1]),
    ([.frm (.w 2) ![.one 4, .one 2], .frm (.w 2) ![.one 5, .one 0], .kap 3 1],
      ![2, 3, 4, 6, 4, 3, 3, 2], ![2, 3, 4, 6, 5, 4, 3, 2],
      ![2, 3, 4, 6, 6, 5, 3, 1], ![2, 3, 4, 6, 5, 4, 3, 1]),
    ([.frm (.w 2) ![.one 5, .one 2], .frm (.w 1) ![.one 3], .frm (.w 1) ![.one 1], .kap 0 4],
      ![2, 3, 5, 7, 6, 5, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 1],
      ![2, 3, 3, 5, 4, 3, 2, 2], ![2, 3, 4, 6, 5, 4, 3, 2])]

set_option maxRecDepth 100000 in
private theorem table3_isWitness : ∀ e ∈ table3, IsWitness e := by decide +kernel

/-- Entries 21 to 25 of the table. -/
def table4 : List (List Factor × Q × Q × Q × Q) := [
    ([.frm (.w 1) ![.one 2], .frm (.w 1) ![.one 5], .frm (.w 1) ![.one 4], .frm (.w 1) ![.one 1],
      .kap 3 0],
      ![3, 4, 5, 8, 7, 5, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 2],
      ![1, 2, 3, 4, 3, 3, 2, 2], ![2, 3, 4, 6, 5, 4, 3, 2]),
    ([.frm .f3 ![.br 1 4, .one 2, .one 5, .one 0], .frm (.w 1) ![.one 3]],
      ![3, 5, 6, 10, 8, 6, 4, 2], ![2, 2, 3, 5, 4, 3, 2, 1],
      ![2, 3, 5, 6, 5, 4, 3, 2], ![2, 3, 4, 5, 4, 3, 2, 1]),
    ([.frm .f1 ![.br 4 0, .one 2], .frm .f1 ![.one 1, .one 5], .frm (.w 1) ![.one 3]],
      ![3, 4, 6, 9, 7, 5, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 1],
      ![3, 4, 5, 7, 6, 5, 3, 2], ![2, 2, 3, 4, 3, 2, 1, 1]),
    ([.frm .f2 ![.br 3 0, .one 2, .one 5], .frm (.w 2) ![.one 1, .one 4]],
      ![3, 3, 5, 7, 6, 5, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 2],
      ![3, 5, 6, 9, 7, 5, 3, 1], ![1, 3, 3, 5, 4, 3, 2, 1]),
    ([.frm .f2 ![.br 1 4, .one 0, .one 2], .frm (.w 1) ![.one 3], .frm (.w 1) ![.one 5]],
      ![3, 5, 6, 9, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 1],
      ![2, 3, 4, 6, 4, 3, 2, 2], ![2, 3, 4, 6, 5, 4, 3, 2])]

set_option maxRecDepth 100000 in
private theorem table4_isWitness : ∀ e ∈ table4, IsWitness e := by decide +kernel

/-- Entries 26 to 30 of the table. -/
def table5 : List (List Factor × Q × Q × Q × Q) := [
    ([.frm .f1 ![.br 3 0, .one 1], .frm (.w 3) ![.one 4, .one 5, .one 2]],
      ![3, 4, 6, 8, 7, 5, 3, 2], ![2, 3, 4, 6, 5, 4, 2, 1],
      ![3, 4, 5, 8, 6, 5, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 1]),
    ([.frm .f1 ![.br 3 1, .one 5], .frm (.w 2) ![.one 0, .one 4], .frm (.w 1) ![.one 2]],
      ![2, 4, 5, 8, 7, 5, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 2],
      ![4, 5, 7, 10, 8, 6, 4, 2], ![2, 2, 3, 4, 3, 3, 2, 1]),
    ([.frm .f1 ![.br 1 3, .one 5], .frm (.w 1) ![.one 2], .frm (.w 1) ![.one 0],
      .frm (.w 1) ![.one 4]],
      ![3, 3, 5, 6, 5, 4, 3, 2], ![2, 3, 4, 6, 5, 4, 3, 2],
      ![3, 5, 6, 10, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 2]),
    ([.frm (.w 5) ![.br 4 1, .one 2, .one 5, .one 0, .one 3]],
      ![3, 5, 6, 9, 7, 5, 3, 1], ![2, 3, 4, 6, 4, 3, 2, 1],
      ![3, 4, 6, 9, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 2]),
    ([.frm .f2 ![.one 1, .one 0, .one 5], .frm .f2 ![.one 2, .one 4, .one 3]],
      ![3, 5, 6, 9, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 2],
      ![3, 5, 6, 9, 7, 5, 3, 1], ![2, 3, 4, 6, 4, 3, 2, 1])]

set_option maxRecDepth 100000 in
private theorem table5_isWitness : ∀ e ∈ table5, IsWitness e := by decide +kernel

/-- Entries 31 to 35 of the table. -/
def table6 : List (List Factor × Q × Q × Q × Q) := [
    ([.frm .f1 ![.one 4, .one 0], .frm .f3 ![.one 5, .one 3, .one 2, .one 1]],
      ![3, 5, 7, 10, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 3, 2, 1],
      ![4, 5, 7, 10, 8, 6, 4, 2], ![2, 2, 3, 4, 3, 3, 2, 1]),
    ([.frm .f1 ![.one 3, .one 5], .frm .f1 ![.one 0, .one 4], .frm .f1 ![.one 1, .one 2]],
      ![4, 5, 7, 10, 8, 6, 4, 2], ![2, 3, 4, 6, 4, 3, 2, 1],
      ![4, 5, 7, 10, 8, 6, 4, 2], ![2, 2, 3, 4, 4, 3, 2, 1]),
    ([.frm (.w 4) ![.br 0 4, .one 2, .one 5, .one 1], .frm (.w 1) ![.one 3]],
      ![3, 5, 6, 10, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 2, 1],
      ![3, 4, 6, 8, 7, 5, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 2]),
    ([.frm (.w 3) ![.br 4 0, .one 3, .one 2], .frm (.w 2) ![.one 5, .one 1]],
      ![3, 5, 6, 9, 7, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 1],
      ![3, 4, 6, 9, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 2]),
    ([.frm (.w 3) ![.br 4 1, .one 5, .one 0], .frm (.w 1) ![.one 2], .frm (.w 1) ![.one 3]],
      ![3, 4, 6, 9, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 2],
      ![3, 5, 6, 9, 7, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 2])]

set_option maxRecDepth 100000 in
private theorem table6_isWitness : ∀ e ∈ table6, IsWitness e := by decide +kernel

/-- Entries 36 to 40 of the table. -/
def table7 : List (List Factor × Q × Q × Q × Q) := [
    ([.frm .f1 ![.one 2, .one 0], .frm .f2 ![.one 4, .one 1, .one 3], .frm (.w 1) ![.one 5]],
      ![4, 5, 7, 10, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 1],
      ![3, 5, 6, 9, 7, 5, 3, 2], ![2, 3, 4, 6, 5, 4, 3, 2]),
    ([.frm .f3 ![.one 0, .one 5, .one 1, .one 4], .frm (.w 2) ![.one 3, .one 2]],
      ![3, 5, 7, 10, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 2],
      ![4, 5, 7, 10, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 1]),
    ([.frm .f3 ![.one 2, .one 0, .one 3, .one 1], .frm (.w 1) ![.one 5], .frm (.w 1) ![.one 4]],
      ![4, 5, 7, 10, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 2],
      ![3, 5, 7, 10, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 2]),
    ([.frm .f1 ![.one 0, .one 5], .frm .f1 ![.one 4, .one 1], .frm (.w 2) ![.one 3, .one 2]],
      ![4, 5, 7, 10, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 1],
      ![4, 5, 7, 10, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 2]),
    ([.frm .f1 ![.one 1, .one 2], .frm .f1 ![.one 4, .one 5], .frm (.w 1) ![.one 3],
      .frm (.w 1) ![.one 0]],
      ![4, 5, 7, 10, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 2],
      ![4, 5, 7, 10, 8, 6, 4, 2], ![2, 3, 4, 6, 5, 4, 3, 2])]

set_option maxRecDepth 100000 in
private theorem table7_isWitness : ∀ e ∈ table7, IsWitness e := by decide +kernel

/-- The table of `40` products of factors with two extremal vectors each. -/
def table : List (List Factor × Q × Q × Q × Q) :=
  table0 ++ table1 ++ table2 ++ table3 ++ table4 ++ table5 ++ table6 ++ table7

/-- Every entry of the table is a witness. -/
theorem table_isWitness : ∀ e ∈ table, IsWitness e := by
  simp only [table, List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨table0_isWitness, table1_isWitness⟩, table2_isWitness⟩, table3_isWitness⟩,
    table4_isWitness⟩, table5_isWitness⟩, table6_isWitness⟩, table7_isWitness⟩

/-- The weights of the entries of the table. -/
def wts : List Q := table.map fun e => FormProduct.wt e.1

/-- The table has `40` weights. -/
theorem wts_length : wts.length = 40 := rfl

/-- The weights of the table are pairwise different. -/
theorem wts_nodup : wts.Nodup := by decide +kernel

end MathlibExt.Algebra.Lie.E8TensorSquare
