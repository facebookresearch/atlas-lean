/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.BerksonFiniteSelection
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Berkson's bias: the spurious difference can have either sign

Three diseases `0`, `1` and `2` occur independently with incidences `p = (0.03, 0.01, 0.1)`, and
a person with none of them is never admitted (`t₀ = 1`). For two choices of the probabilities `t`
that a disease does not bring its bearer to hospital, `hospitalFrequency_tables` compares the
frequency of disease `0` among admitted persons with disease `1` with its frequency among admitted
persons with disease `2` and without disease `1`. With `t = (0.95, 0.95, 0.95)` the first
frequency is the smaller one; with `t = (0.85, 0.95, 0.80)` it is the larger one.

Each frequency is a quotient of finite sums over the subsets of `Fin 3`. The proof lists the
subsets in each group and their complements by evaluation, expands the sums and products, and
compares the resulting rational numbers.
-/

namespace WantedExt.Biology.StatisticalGenetics.BerksonBiasWanted

open Domains.Biology.StatisticalGenetics.BerksonFiniteSelection
  (diseaseSetProb admissionProb hospitalMass hospitalFrequency)
open Finset

/-- **The spurious difference can have either sign** (Berkson 1946, Tables 7 and 9). Take three
diseases, cholecystitis `0`, diabetes `1` and refractive errors `2`, with incidences
`p = (0.03, 0.01, 0.1)` and `t₀ = 1`. Compare the frequency of cholecystitis among admitted
diabetics with its frequency among admitted persons with refractive errors and no diabetes.
With equal selective rates `s = (0.05, 0.05, 0.05)` it is lower among the diabetics (Table 7:
about 5.45% against 5.69%). With `s = (0.15, 0.05, 0.20)` it is higher (Table 9: about 8.55%
against 4.72%). In the population the frequency is 3% in both groups.

Source: Berkson (1946), Tables 5, 7 and 9. -/
public theorem hospitalFrequency_tables :
    hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.95, 0.95, 0.95] (fun S => 1 ∈ S) 0 <
        hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.95, 0.95, 0.95] (fun S => 2 ∈ S ∧ 1 ∉ S) 0 ∧
      hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.85, 0.95, 0.80] (fun S => 2 ∈ S ∧ 1 ∉ S) 0 <
        hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.85, 0.95, 0.80] (fun S => 1 ∈ S) 0 := by
  -- The two groups and their members with disease `0`, listed by evaluation.
  have hD : univ.filter (fun S : Finset (Fin 3) => 1 ∈ S) = {{1}, {0, 1}, {1, 2}, {0, 1, 2}} := by
    decide
  have hD0 : univ.filter (fun S : Finset (Fin 3) => 1 ∈ S ∧ 0 ∈ S) = {{0, 1}, {0, 1, 2}} := by
    decide
  have hR : univ.filter (fun S : Finset (Fin 3) => 2 ∈ S ∧ 1 ∉ S) = {{2}, {0, 2}} := by
    decide
  have hR0 : univ.filter (fun S : Finset (Fin 3) => (2 ∈ S ∧ 1 ∉ S) ∧ 0 ∈ S) = {{0, 2}} := by
    decide
  -- The complements of the six sets that occur.
  have c1 : ({1} : Finset (Fin 3))ᶜ = {0, 2} := by decide
  have c01 : ({0, 1} : Finset (Fin 3))ᶜ = {2} := by decide
  have c12 : ({1, 2} : Finset (Fin 3))ᶜ = {0} := by decide
  have c012 : ({0, 1, 2} : Finset (Fin 3))ᶜ = ∅ := by decide
  have c2 : ({2} : Finset (Fin 3))ᶜ = {0, 1} := by decide
  have c02 : ({0, 2} : Finset (Fin 3))ᶜ = {1} := by decide
  simp (disch := decide) only [hospitalFrequency, hD, hD0, hR, hR0, sum_insert, sum_singleton,
    hospitalMass, diseaseSetProb, admissionProb, c1, c01, c12, c012, c2, c02, prod_insert,
    prod_singleton, prod_empty]
  norm_num [Matrix.cons_val_two]

end WantedExt.Biology.StatisticalGenetics.BerksonBiasWanted
