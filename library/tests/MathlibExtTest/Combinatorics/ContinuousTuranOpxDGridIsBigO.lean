/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpxDGridIsBigO
import Mathlib.Tactic.NormNum

/-!
# Tests for the higher-dimensional grid upper bound

The examples cover zero dimensions, an empty coordinate, singleton grids, and irregular
nonempty grids in dimensions one, two, and three.
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxDGridIsBigO

open MetaMathlibExt

example : (fun n : ℕ => opxD 0 n (Set.univ.pi fun i : Fin 0 =>
      ((Fin.elim0 i : Finset ℝ) : Set ℝ))) =O[Filter.atTop] (fun _ : ℕ => (1 : ℝ)) := by
  convert opxD_grid_isBigO (fun i : Fin 0 => (Fin.elim0 i : Finset ℝ)) using 1
  funext n
  simp

example :
    (fun n : ℕ => opxD 3 n (Set.univ.pi fun i =>
      (![({-3, 4} : Finset ℝ), ∅, {0, 1, 7, 9}] i : Set ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 : ℝ)) := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  convert opxD_grid_isBigO ![({-3, 4} : Finset ℝ), ∅, {0, 1, 7, 9}] using 1
  norm_num [Fin.prod_univ_three, hu, Finset.sup_insert,
      Finset.sup_singleton]

example :
    (fun n : ℕ => opxD 3 n (Set.univ.pi fun i =>
      (![({-3} : Finset ℝ), {4}, {7}] i : Set ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (2 : ℝ)) := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  convert opxD_grid_isBigO ![({-3} : Finset ℝ), {4}, {7}] using 1
  norm_num [Fin.prod_univ_three, hu, Finset.sup_insert,
      Finset.sup_singleton]

example :
    (fun n : ℕ => opxD 1 n (Set.univ.pi fun _ : Fin 1 =>
      (({-3, 0, 7} : Finset ℝ) : Set ℝ)))
      =O[Filter.atTop] (fun _ : ℕ => (1 : ℝ)) := by
  have hu : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  have hc : ({-3, 0, 7} : Finset ℝ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
  convert opxD_grid_isBigO (fun _ : Fin 1 => ({-3, 0, 7} : Finset ℝ)) using 1
  funext n
  norm_num [hc, Fin.prod_univ_one, hu, Finset.sup_singleton]

example :
    (fun n : ℕ => opxD 2 n (Set.univ.pi fun i =>
      (![({-3, 4} : Finset ℝ), {0, 1, 7}] i : Set ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  convert opxD_grid_isBigO ![({-3, 4} : Finset ℝ), {0, 1, 7}] using 1
  norm_num [Fin.prod_univ_two, hu, Finset.sup_insert,
      Finset.sup_singleton]

example :
    (fun n : ℕ => opxD 2 n (Set.univ.pi fun i =>
      (![({0, 1, 7} : Finset ℝ), {-3, 4}] i : Set ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  convert opxD_grid_isBigO ![({0, 1, 7} : Finset ℝ), {-3, 4}] using 1
  norm_num [Fin.prod_univ_two, hu, Finset.sup_insert,
      Finset.sup_singleton]

example :
    (fun n : ℕ => opxD 3 n (Set.univ.pi fun i =>
      (![({-3, 4} : Finset ℝ), {0, 1, 7}, {-2, 0, 5, 11}] i : Set ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (17 / 6 : ℝ)) := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  convert opxD_grid_isBigO ![({-3, 4} : Finset ℝ), {0, 1, 7}, {-2, 0, 5, 11}] using 1
  norm_num [Fin.prod_univ_three, hu, Finset.sup_insert,
      Finset.sup_singleton]

end MathlibExtTest.Combinatorics.ContinuousTuranOpxDGridIsBigO
