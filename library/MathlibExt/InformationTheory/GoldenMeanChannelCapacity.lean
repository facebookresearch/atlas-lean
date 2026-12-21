/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.List.OfFn
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators

namespace InformationTheory

open Filter Finset Real
open scoped Topology goldenRatio

/-- **Capacity when consecutive ones are forbidden.** A binary noiseless channel accepts
exactly the words with no neighboring pair of ones. With no restriction on the first symbol,
there are $F_{n+2}$ legal words of length $n$, where $F_0=0$, $F_1=1$ and Fibonacci numbers
satisfy $F_{n+2}=F_{n+1}+F_n$. Capacity, the limiting base-two logarithm of this count per
symbol, is $\log_2((1+\sqrt5)/2)$ bits per channel use.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003), §17.1 (Example 17.1), §17.2 ((17.10)) and §17.3 (Figure 17.5(a),
(17.11)–(17.12)) (not read; unverified), counts the admissible words by Fibonacci numbers and
gives the capacity as the base-two logarithm of the golden ratio.

Source: R. Tonelli, *Fibonacci-like sequences and shift spaces in symbolic dynamics*,
arXiv:0708.4370v1 (2007), §III.A, Lemma 1 and (6), and §V, (15)–(17), gives the Fibonacci word
count and the logarithm of its growth rate. Here Fibonacci indexing starts at 0 and the
logarithm is base two. <https://arxiv.org/pdf/0708.4370> The bounds
$\varphi^n\le F_{n+2}\le\varphi^{n+1}$, with $\varphi=(1+\sqrt5)/2$, used to prove the limit
are derived here. -/
public theorem golden_mean_channel_capacity :
    let count := fun n => (univ.filter fun w : Fin n → Bool =>
      (List.ofFn w).IsChain (fun a b => ¬(a = true ∧ b = true))).card
    (∀ n, count n = Nat.fib (n+2)) ∧ Tendsto (fun n => logb 2 (count n) / n) atTop
      (𝓝 (logb 2 goldenRatio)) := by
  classical
  intro count
  let ok := fun a b : Bool => ¬(a = true ∧ b = true)
  let C := fun b n => ∑ w : Fin n → Bool, if (b :: List.ofFn w).IsChain ok then 1 else 0
  have succ (b : Bool) (n : ℕ) : C b (n+1) = C false n + if b then 0 else C true n := by
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    dsimp only [C]; rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool];
    cases b <;> simp [e,ok,List.isChain_cons_cons,add_comm]
  have fib (n) : C false n = Nat.fib (n+2) ∧ C true n = Nat.fib (n+1) := by
    induction n with
    | zero => simp [C]
    | succ n ih =>
      rw [succ,succ]; simp only [Bool.false_eq_true,ite_false,ite_true,add_zero,ih.1,ih.2]
      rw [Nat.fib_add_two (n := n+1)]; exact ⟨Nat.add_comm _ _,trivial⟩
  have eq (n) : count n = Nat.fib (n+2) := by
    have same (l : List Bool) : (false::l).IsChain ok ↔ l.IsChain ok := by cases l <;> simp [ok]
    simpa only [C, same, count, card_filter,ok] using (fib n).1
  refine ⟨eq,?_⟩
  have bounds (n : ℕ) : φ^n ≤ (Nat.fib (n+2):ℝ) ∧ (Nat.fib (n+2):ℝ) ≤ φ^(n+1) := by
    induction n using Nat.twoStepInduction with
    | zero => norm_num [one_lt_goldenRatio.le]
    | one =>
      norm_num [goldenRatio_sq]; constructor <;> linarith [goldenRatio_lt_two,one_lt_goldenRatio]
    | more n ih ih' =>
      have phi_rec (k : ℕ) : φ^(k+2) = φ^(k+1)+φ^k := by rw [pow_add,goldenRatio_sq,pow_succ]; ring
      rw [show n+2+2 = (n+2)+2 by rfl, Nat.fib_add_two (n := n+2), Nat.cast_add]
      exact ⟨(phi_rec n).le.trans (by linarith [ih.1,ih'.1]),
        (show (_:ℝ) ≤ φ^(n+1+1)+φ^(n+1) by linarith [ih.2,ih'.2]).trans_eq (phi_rec (n+1)).symm⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n : ℕ => logb 2 φ + logb 2 φ/n) atTop (𝓝 (logb 2 φ)) by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (logb 2 φ)).const_add (logb 2 φ))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [eq,le_div_iff₀ pos,mul_comm,← logb_pow]
    exact logb_le_logb_of_le (by norm_num) (pow_pos goldenRatio_pos _) (bounds n).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : 0 < (n:ℝ) := by exact_mod_cast hn
    have q := logb_le_logb_of_le (b := 2) (by norm_num)
      ((pow_pos goldenRatio_pos n).trans_le (bounds n).1) (bounds n).2
    rw [logb_pow] at q; rw [eq,div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']; push_cast at q
    linarith

end InformationTheory
