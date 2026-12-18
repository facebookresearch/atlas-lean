/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedHofstadterOrder
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLEqAddHofCount
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLIterateBasic
public import MathlibExt.NumberTheory.GeneralizedHofstadterGaloisInsertion
public import MathlibExt.NumberTheory.GeneralizedHofstadterIterateCounts
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLSuccComparison
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterFIterateEventuallyLtOfRootPowLt
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterFLeSucc
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofCountEqWitnesses

import all MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterFIterateEventuallyLtOfRootPowLt

/-!
# Limits of Hofstadter iterates and letter frequencies

This module proves `MetaMathlibExt.hofstadter_limits`: the growth rates of iterated
Hofstadter functions and substitution lengths, and the frequencies of all letters.
-/

open Filter Topology

namespace MetaMathlibExt

@[expose] public section

section Helpers

private theorem hofstadter_root_inv {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hpa : a ^ k + a - 1 = 0)
    (hb : 0 < b) (hpb : b ^ k - b ^ (k - 1) - 1 = 0) : b = a⁻¹ := by
  have hpow : b ^ k = b ^ (k - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hroot : (b⁻¹) ^ k = 1 - b⁻¹ := by
    rw [inv_pow, inv_eq_one_div (b ^ k), div_eq_iff (pow_ne_zero _ hb.ne')]
    calc
      1 = b ^ k - b ^ (k - 1) := by linarith
      _ = (1 - b⁻¹) * b ^ k := by
        rw [hpow]
        field_simp
  have hmono : StrictMonoOn (fun x : ℝ => x ^ k + x) (Set.Ici 0) := by
    intro x hx y _ hxy
    exact add_lt_add_of_le_of_lt (pow_le_pow_left₀ hx hxy.le _) hxy
  have he : a = b⁻¹ := hmono.injOn ha.le (inv_pos.mpr hb).le (by linarith)
  rw [he, inv_inv]

private lemma identity_ratio_limit :
    Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (div_self (by exact_mod_cast (Nat.zero_lt_one.trans_le hn).ne' :
    (n : ℝ) ≠ 0)).symm

private lemma length_iterate_limit {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : 0 < a ∧ a ^ k + a - 1 = 0) (j : ℕ) :
    Tendsto (fun n => ((hofL k)^[j] n : ℝ) / n) atTop (𝓝 ((a⁻¹) ^ j)) := by
  have hmono : Monotone (hofL k) := by
    simpa only [Function.iterate_one] using
      (hofL_iterate_basic hk 1).2.2.2.2.2.1.monotone
  have hle (n : ℕ) : n ≤ hofL k n := by
    simpa only [Function.iterate_one] using (hofL_iterate_basic hk 1).2.2.2.2.2.2.1 n |>.1
  have ht : Tendsto (hofL k) atTop atTop :=
    hmono.tendsto_atTop_atTop fun b => ⟨b, hle b⟩
  induction j with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero] using identity_ratio_limit
  | succ j ih =>
    have h := (ih.comp ht).mul (length_limit hk ha)
    rw [pow_succ]
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (hofL k n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_one.trans_le (hn.trans (hle n))).ne'
    simp only [Function.comp_apply, Function.iterate_succ_apply]
    field_simp [hp]

private lemma remove_count_shift (f : ℕ → ℕ) (i : ℕ) {c : ℝ}
    (h : Tendsto (fun n : ℕ => (f (n + i) : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 c) := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) / (n + i)) atTop (𝓝 1) := by
    have ht := ((tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)).const_add 1).inv₀
      (by norm_num : (1 + 0 : ℝ) ≠ 0)
    simp only [add_zero, inv_one] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans_le hn).ne'
    field_simp [hp]
  apply (tendsto_add_atTop_iff_nat i).mp
  have ht := h.mul hr
  simp only [mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans_le hn).ne'
  simp only [Nat.cast_add]
  field_simp [hp]

end Helpers

/-- **Limits of Hofstadter iterates and letter frequencies.** Let $k \ge 1$ and $j \ge 0$, let
$\alpha > 0$ satisfy $\alpha^k + \alpha - 1 = 0$ and let $\beta > 0$ satisfy
$\beta^k - \beta^{k-1} - 1 = 0$. Write $f^j$ for the $j$-fold iterate of a function $f$ and let
$F_k$ be the generalized Hofstadter function. Let $\tau_k$ be the substitution on letters with
$\tau_k(k) = k\,1$ and $\tau_k(i) = i + 1$ for $1 \le i < k$, let $x_k$ be the infinite word fixed
by $\tau_k$ that is the limit of the words $\tau_k^m(k)$, write $x_k[m]$ for its letter at index
$m$ (counting from $0$) and $x_k[0:n)$ for its prefix of length $n$, let
$L_k(n) = |\tau_k(x_k[0:n))|$, and for a letter $i$ let $C_k^{(=i)}(n)$ be the number of indices
$m < n$ with $x_k[m] = i$. Then, as $n \to \infty$: $F_k^j(n)/n \to \alpha^j$;
$L_k^j(n)/n \to \beta^j$; $C_k^{(=i)}(n)/n \to \alpha^{k+i-1}$ for every $i$ with $1 \le i < k$;
and $C_k^{(=k)}(n)/n \to \alpha^{k-1}$. Moreover $\alpha^{k-1} = \beta - 1$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Theorem 14 (`jis-2026-26.3.3-thm-14`). -/
public theorem hofstadter_limits {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {α β : ℝ}
    (hα : 0 < α ∧ α ^ k + α - 1 = 0) (hβ : 0 < β ∧ β ^ k - β ^ (k - 1) - 1 = 0) :
    Tendsto (fun n : ℕ => ((hofstadterF k)^[j] n : ℝ) / n) atTop (𝓝 (α ^ j)) ∧
      Tendsto (fun n : ℕ => ((hofL k)^[j] n : ℝ) / n) atTop (𝓝 (β ^ j)) ∧
      (∀ i, 1 ≤ i → i < k →
        Tendsto (fun n : ℕ => (hofCount k (· = i) n : ℝ) / n) atTop (𝓝 (α ^ (k + i - 1)))) ∧
      Tendsto (fun n : ℕ => (hofCount k (· = k) n : ℝ) / n) atTop (𝓝 (α ^ (k - 1))) ∧
      α ^ (k - 1) = β - 1
    := by
  have hroot : β = α⁻¹ := hofstadter_root_inv hk hα.1 hα.2 hβ.1 hβ.2
  have hsum : Tendsto (fun n : ℕ => (hofL k n : ℝ) / n)
      atTop (𝓝 (1 + α ^ (k - 1))) := by
    have h := identity_ratio_limit.add (iterate_limit hk hα (k - 1))
    convert h using 1
    ext n
    rw [(hofL_eq_add_hofCount hk n).2, Nat.cast_add, add_div]
  have hrel := tendsto_nhds_unique (length_limit hk hα) hsum
  refine ⟨iterate_limit hk hα j, ?_, ?_, ?_, ?_⟩
  · simpa only [hroot] using length_iterate_limit hk hα j
  · intro i hi hik
    apply remove_count_shift (hofCount k (· = i)) i
    simpa only [← (hofstadterF_iterate_eq_hofCount hk _).2.2 i hi hik] using
      iterate_limit hk hα (k + i - 1)
  · simpa only [← (hofstadterF_iterate_eq_hofCount hk _).1] using
      iterate_limit hk hα (k - 1)
  · rw [hroot]
    linarith

end

end MetaMathlibExt
