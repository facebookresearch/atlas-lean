/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.WeakErgodicityTendstoNormalizeSub

/-!
# Tests for weak ergodicity

Two-age examples use changing strictly positive matrices with block length one, and changing
Leslie matrices with zero entries and block length two. Distinct initial populations include
both zero-coordinate and strictly positive starts.

Sources: A. López, *Problems in Stable Population Theory*, Office of Population Research,
Princeton (1961), chs. III–IV; J. E. Cohen, "Ergodicity of age structure in populations with
Markovian vital rates, II", Adv. Appl. Probab. 9 (1977) 18–37, p. 19; J. E. Cohen,
"Multiregional age-structured populations with changing rates: weak and stochastic ergodic
theorems" (1982), §3, pp. 481–484, citing J. Hajnal (1976) for ergodic sets and
Golubitsky, Keeler and Rothschild (1975) for the uniform contraction.
-/

@[expose] public section

namespace DomainsTest.Biology.Ecology.WeakErgodicityTendstoNormalizeSub

open Matrix Filter Topology
open WantedExt.Biology.Ecology.WeakErgodicityWanted

private def positiveMatrix (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, 1; 1, 2]

private def leslieMatrix (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, 1; 1, 0]

private theorem positive_ergodic :
    IsErgodicSet {positiveMatrix 1, positiveMatrix 2} 1 (1 / 2) := by
  constructor
  · norm_num
  · norm_num
  · intro M hM i j
    rcases hM with rfl | hM
    · fin_cases i <;> fin_cases j <;> norm_num [positiveMatrix]
    · rcases hM with rfl
      fin_cases i <;> fin_cases j <;> norm_num [positiveMatrix]
  · intro Ms hMs i j
    have h := hMs 0
    rcases h with h | h
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      rw [h]
      fin_cases i <;> fin_cases j <;> norm_num [positiveMatrix]
    · rcases h with h
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      rw [h]
      fin_cases i <;> fin_cases j <;> norm_num [positiveMatrix]
  · intro M hM i j k l _
    rcases hM with rfl | hM
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        norm_num [positiveMatrix]
    · rcases hM with rfl
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        norm_num [positiveMatrix]

private theorem leslie_ergodic :
    IsErgodicSet {leslieMatrix 1, leslieMatrix 2} 2 (1 / 2) := by
  constructor
  · norm_num
  · norm_num
  · intro M hM i j
    rcases hM with rfl | hM
    · fin_cases i <;> fin_cases j <;> norm_num [leslieMatrix]
    · rcases hM with rfl
      fin_cases i <;> fin_cases j <;> norm_num [leslieMatrix]
  · intro Ms hMs i j
    have h0 := hMs 0
    have h1 := hMs 1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [List.ofFn_succ, h0, h1, leslieMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · intro M hM i j k l hij
    rcases hM with rfl | hM
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        norm_num [leslieMatrix] at *
    · rcases hM with rfl
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        norm_num [leslieMatrix] at *

example :
    Tendsto (fun t => ‖normalize (forwardProduct
      (fun s => if s % 2 = 0 then positiveMatrix 1 else positiveMatrix 2) t *ᵥ ![1, 0]) -
      normalize (forwardProduct
      (fun s => if s % 2 = 0 then positiveMatrix 1 else positiveMatrix 2) t *ᵥ ![0, 1])‖)
      atTop (𝓝 0) := by
  apply tendsto_normalize_sub (by norm_num) positive_ergodic
  · intro t
    split_ifs <;> simp
  · intro i; fin_cases i <;> norm_num
  · intro h; have h0 := congrFun h 0; norm_num at h0
  · intro i; fin_cases i <;> norm_num
  · intro h; have h1 := congrFun h 1; norm_num at h1

example :
    Tendsto (fun t => ‖normalize (forwardProduct
      (fun s => if s % 2 = 0 then leslieMatrix 1 else leslieMatrix 2) t *ᵥ ![1, 0]) -
      normalize (forwardProduct
      (fun s => if s % 2 = 0 then leslieMatrix 1 else leslieMatrix 2) t *ᵥ ![0, 1])‖)
      atTop (𝓝 0) := by
  apply tendsto_normalize_sub (by norm_num) leslie_ergodic
  · intro t
    split_ifs <;> simp
  · intro i; fin_cases i <;> norm_num
  · intro h; have h0 := congrFun h 0; norm_num at h0
  · intro i; fin_cases i <;> norm_num
  · intro h; have h1 := congrFun h 1; norm_num at h1

example :
    Tendsto (fun t => ‖normalize (forwardProduct
      (fun s => if s % 2 = 0 then leslieMatrix 1 else leslieMatrix 2) t *ᵥ ![2, 1]) -
      normalize (forwardProduct
      (fun s => if s % 2 = 0 then leslieMatrix 1 else leslieMatrix 2) t *ᵥ ![1, 3])‖)
      atTop (𝓝 0) := by
  apply tendsto_normalize_sub (by norm_num) leslie_ergodic
  · intro t
    split_ifs <;> simp
  · intro i; fin_cases i <;> norm_num
  · intro h; have h0 := congrFun h 0; norm_num at h0
  · intro i; fin_cases i <;> norm_num
  · intro h; have h0 := congrFun h 0; norm_num at h0

end DomainsTest.Biology.Ecology.WeakErgodicityTendstoNormalizeSub
