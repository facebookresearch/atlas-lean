/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Growth of the roots of a split Thue family

Statements from Tobias Hilgart, *On Split Families of Thue Equations with Linear Recurrence
Sequences as Factors*, INTEGERS 25 (2025), Article A35.

The integer sequences `G 1, …, G d` are simple linear recurrences, written through their
closed formulas `G i n = ∑_{r ∈ R i} c i r * r ^ n` (distinct complex roots, nonzero
coefficients). `γ i` is the dominant root of `G i` (real and nonnegative, as the paper
assumes), and `δ (d - 1)`, `δ d` are the second dominant roots of `G (d - 1)`, `G d`.

The roots `α⁽ⁱ⁾ = α n i` of `fₙ(x, 1) = ∏ (x - G k n) - 1` are labelled as in the paper,
`α⁽ⁱ⁾` being the root close to `G i n`. This module defines `IsSplitThueRecurrenceFamily`
and proves that each root is eventually at least a constant times `γ i ^ n`, and that
distinct labels stay separated by `c * ‖δ d‖ ^ n` (critical pair) or
`c * max (γ i) (γ j) ^ n` (other pairs).
-/

namespace MetaMathlibExt

namespace SplitThueRecurrence

/-- Let $d \ge 3$ and let $\gamma : \mathbb{N} \to \mathbb{R}$ be strictly increasing on
$\{1, \dots, d - 1\}$ with $\gamma_1 > 0$ and $\gamma_{d-1} = \gamma_d$. Then $\gamma_i > 0$ for
every $i \in \{1, \dots, d\}$.

Source: derived here. -/
public theorem pos_gamma_of_mem {d : ℕ} {γ : ℕ → ℝ}
    (hγ₁ : 0 < γ 1)
    (hmono : StrictMonoOn γ (Set.Icc 1 (d - 1)))
    (hγeq : γ (d - 1) = γ d)
    (hd : 3 ≤ d)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 d) : 0 < γ i := by
  rw [Finset.mem_Icc] at hi
  by_cases hle : i ≤ d - 1
  · have h1 : (1 : ℕ) ∈ Set.Icc 1 (d - 1) := ⟨le_rfl, by omega⟩
    have hi' : i ∈ Set.Icc 1 (d - 1) := ⟨hi.1, hle⟩
    exact lt_of_lt_of_le hγ₁ (hmono.monotoneOn h1 hi' hi.1)
  · have hid : i = d := by omega
    have h1 : (1 : ℕ) ∈ Set.Icc 1 (d - 1) := ⟨le_rfl, by omega⟩
    have hd' : d - 1 ∈ Set.Icc 1 (d - 1) := ⟨by omega, le_rfl⟩
    have hle' : γ 1 ≤ γ (d - 1) := hmono.monotoneOn h1 hd' (by omega)
    rw [hid, ← hγeq]
    exact lt_of_lt_of_le hγ₁ hle'

private theorem abs_sub_le_of_offsets {a b u v : ℝ} (hu : |a - u| < 1 / 2)
    (hv : |b - v| < 1 / 2) : |u - v| - |a - b| ≤ 1 := by
  have h := abs_sub_abs_le_abs_sub (u - v) (a - b)
  have heq : (u - v) - (a - b) = (u - a) + (b - v) := by ring
  rw [heq] at h
  have h2 := abs_add_le (u - a) (b - v)
  rw [abs_sub_comm u a] at h2
  linarith [h, h2, hu, hv]

private theorem abs_sub_le_of_offset {a u v : ℝ} (hu : |a - u| < 1 / 2) :
    |u - v| - |a - v| ≤ 1 / 2 := by
  have h := abs_sub_abs_le_abs_sub (u - v) (a - v)
  have heq : (u - v) - (a - v) = u - a := by ring
  rw [heq, abs_sub_comm u a] at h
  linarith

/-- For natural numbers $d$, $i$ and $j$, if $\{i, j\} = \{d - 1, d\}$ as finite sets, then
$i = d - 1$ and $j = d$, or $i = d$ and $j = d - 1$; here $d - 1$ is truncated subtraction. This is
`Set.pair_eq_pair_iff` applied to the underlying sets.

Source: derived here. -/
public theorem order_of_pair_eq {d i j : ℕ} (heq : ({i, j} : Finset ℕ) = {d - 1, d}) :
    (i = d - 1 ∧ j = d) ∨ (i = d ∧ j = d - 1) :=
  Set.pair_eq_pair_iff.mp (by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      congrArg (fun s : Finset ℕ => (s : Set ℕ)) heq)

/-- Let $d \ge 3$ and let $\gamma : \mathbb{N} \to \mathbb{R}$ be strictly increasing on
$\{1, \dots, d - 1\}$ with $\gamma_{d-1} = \gamma_d$. For distinct $i, j \in \{1, \dots, d\}$ with
$\{i, j\} \ne \{d - 1, d\}$, $\gamma_i \ne \gamma_j$.

Source: derived here. -/
public theorem gamma_ne_of_pair_ne {d : ℕ} {γ : ℕ → ℝ}
    (hmono : StrictMonoOn γ (Set.Icc 1 (d - 1)))
    (hγeq : γ (d - 1) = γ d)
    (hd : 3 ≤ d)
    {i j : ℕ} (hi : i ∈ Finset.Icc 1 d) (hj : j ∈ Finset.Icc 1 d)
    (hij : i ≠ j) (hpair : ({i, j} : Finset ℕ) ≠ {d - 1, d}) :
    γ i ≠ γ j := by
  rw [Finset.mem_Icc] at hi hj
  by_cases hi' : i ≤ d - 1
  · by_cases hj' : j ≤ d - 1
    · have hi1 : i ∈ Set.Icc 1 (d - 1) := ⟨hi.1, hi'⟩
      have hj1 : j ∈ Set.Icc 1 (d - 1) := ⟨hj.1, hj'⟩
      exact hmono.injOn.ne hi1 hj1 hij
    · have hjd : j = d := by omega
      have hi2 : i ≠ d - 1 := by
        intro hcon
        apply hpair
        rw [hcon, hjd]
      have hi3 : i ≤ d - 2 := by omega
      have hi1m : i ∈ Set.Icc 1 (d - 1) := ⟨hi.1, hi'⟩
      have hd1m : d - 1 ∈ Set.Icc 1 (d - 1) := ⟨by omega, le_rfl⟩
      have hlt : γ i < γ (d - 1) := hmono hi1m hd1m (by omega)
      rw [hjd, ← hγeq]
      exact ne_of_lt hlt
  · have hid : i = d := by omega
    by_cases hj' : j ≤ d - 1
    · have hj2 : j ≠ d - 1 := by
        intro hcon
        apply hpair
        rw [hid, hcon, Finset.pair_comm]
      have hj3 : j ≤ d - 2 := by omega
      have hj1m : j ∈ Set.Icc 1 (d - 1) := ⟨hj.1, hj'⟩
      have hd1m : d - 1 ∈ Set.Icc 1 (d - 1) := ⟨by omega, le_rfl⟩
      have hlt : γ j < γ (d - 1) := hmono hj1m hd1m (by omega)
      rw [hid, ← hγeq]
      exact ne_of_gt hlt
    · have hjd : j = d := by omega
      exact absurd (hid.trans hjd.symm) hij

/-- Let $d \ge 3$ and let $\gamma : \mathbb{N} \to \mathbb{R}$ be strictly increasing on
$\{1, \dots, d - 1\}$ with $\gamma_{d-1} = \gamma_d$ and $\gamma_i \ge 1$ for every
$i \in \{1, \dots, d\}$. For distinct $i, j \in \{1, \dots, d\}$ with $\{i, j\} \ne \{d - 1, d\}$,
$\max(\gamma_i, \gamma_j) > 1$.

Source: derived here. -/
public theorem max_gt_one_of_pair_ne {d : ℕ} {γ : ℕ → ℝ}
    (hmono : StrictMonoOn γ (Set.Icc 1 (d - 1)))
    (hγeq : γ (d - 1) = γ d)
    (hd : 3 ≤ d)
    (hγ1 : ∀ i ∈ Finset.Icc 1 d, 1 ≤ γ i)
    {i j : ℕ} (hi : i ∈ Finset.Icc 1 d) (hj : j ∈ Finset.Icc 1 d)
    (hij : i ≠ j) (hpair : ({i, j} : Finset ℕ) ≠ {d - 1, d}) :
    1 < max (γ i) (γ j) := by
  have hγne := gamma_ne_of_pair_ne hmono hγeq hd hi hj hij hpair
  rcases lt_or_gt_of_ne hγne with hlt | hgt
  · rw [max_eq_right (le_of_lt hlt)]
    exact lt_of_le_of_lt (hγ1 i hi) hlt
  · rw [max_eq_left (le_of_lt hgt)]
    exact lt_of_le_of_lt (hγ1 j hj) hgt

private theorem skolemize_mem {ι : Type*} {e : Finset ι} {P : ι → ℝ → ℕ → ℕ → Prop}
    (h : ∀ x ∈ e, ∃ cc > 0, ∃ N : ℕ, ∀ n ≥ N, P x cc N n) :
    ∃ f : ι → ℝ × ℕ, ∀ x ∈ e, 0 < (f x).1 ∧ ∀ n ≥ (f x).2, P x (f x).1 (f x).2 n := by
  have hsk : ∀ x : ι, ∃ p : ℝ × ℕ, x ∈ e → 0 < p.1 ∧ ∀ n ≥ p.2, P x p.1 p.2 n := by
    intro x
    by_cases hx : x ∈ e
    · obtain ⟨cc, hcc, N, hN⟩ := h x hx
      exact ⟨(cc, N), fun _ => ⟨hcc, hN⟩⟩
    · exact ⟨(1, 0), fun h => absurd h hx⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp hsk
  exact ⟨f, fun x hx => hf x hx⟩

/-- Let $d \in \mathbb{N}$ and, for each $i \in \{1, \dots, d\}$, let
$G_i : \mathbb{N} \to \mathbb{Z}$ satisfy $G_i(n) = \sum_{r \in R_i} c_i(r) \, r^n$ for every $n$,
where $R_i \subset \mathbb{C}$ is finite and $c_i(r) \ne 0$ for $r \in R_i$, and let
$\gamma_i \in \mathbb{R}$ lie in $R_i$ with $|r| < \gamma_i$ for every
$r \in R_i \setminus \{\gamma_i\}$. Then for every $i \in \{1, \dots, d\}$ with $\gamma_i > 0$,
$G_i(n) / \gamma_i^n \to c_i(\gamma_i)$ in $\mathbb{C}$ as $n \to \infty$.

Source: derived here. -/
public theorem tendsto_G_div_pow {d : ℕ} {G : ℕ → ℕ → ℤ} {γ : ℕ → ℝ}
    {R : ℕ → Finset ℂ} {c : ℕ → ℂ → ℂ}
    (hG : ∀ i ∈ Finset.Icc 1 d, (∀ r ∈ R i, c i r ≠ 0) ∧
      ∀ n, (G i n : ℂ) = ∑ r ∈ R i, c i r * r ^ n)
    (hdom : ∀ i ∈ Finset.Icc 1 d, ((γ i : ℝ) : ℂ) ∈ R i ∧
      ∀ r ∈ R i, r ≠ γ i → ‖r‖ < γ i)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 d) (hpos : 0 < γ i) :
    Filter.Tendsto (fun n => (G i n : ℂ) / (γ i : ℂ) ^ n) Filter.atTop
      (nhds (c i (γ i))) := by
  obtain ⟨-, hGn⟩ := hG i hi
  obtain ⟨hgRi, hlt⟩ := hdom i hi
  have hg0 : ((γ i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have heq : ∀ n : ℕ, (G i n : ℂ) / (γ i : ℂ) ^ n
      = c i (γ i) + ∑ r ∈ (R i).erase (γ i), c i r * (r / (γ i : ℂ)) ^ n := by
    intro n
    have hterm_eq : ∀ r : ℂ, (c i r * r ^ n) * ((γ i : ℂ) ^ n)⁻¹
        = c i r * (r / (γ i : ℂ)) ^ n := by
      intro r
      rw [mul_assoc, ← div_eq_mul_inv, ← div_pow]
    rw [hGn n, div_eq_mul_inv]
    calc (∑ r ∈ R i, c i r * r ^ n) * ((γ i : ℂ) ^ n)⁻¹
        = ∑ r ∈ R i, (c i r * r ^ n) * ((γ i : ℂ) ^ n)⁻¹ := Finset.sum_mul _ _ _
      _ = ∑ r ∈ R i, c i r * (r / (γ i : ℂ)) ^ n :=
          Finset.sum_congr rfl (fun r _ => hterm_eq r)
      _ = c i (γ i) + ∑ r ∈ (R i).erase (γ i), c i r * (r / (γ i : ℂ)) ^ n := by
          rw [← Finset.add_sum_erase _ _ hgRi]
          simp only [div_self hg0, one_pow, mul_one]
  have hterm : ∀ r ∈ (R i).erase (γ i),
      Filter.Tendsto (fun n : ℕ => c i r * (r / (γ i : ℂ)) ^ n) Filter.atTop
        (nhds 0) := by
    intro r hr
    have hrne : r ≠ ((γ i : ℝ) : ℂ) := Finset.ne_of_mem_erase hr
    have hmem : r ∈ R i := (Finset.mem_erase.mp hr).2
    have hnorm : ‖r / (γ i : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (le_of_lt hpos), div_lt_one hpos]
      exact hlt r hmem hrne
    have h0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
    have hmul := h0.const_mul (c i r)
    simpa using hmul
  have hsum : Filter.Tendsto
      (fun n : ℕ => ∑ r ∈ (R i).erase (γ i), c i r * (r / (γ i : ℂ)) ^ n)
      Filter.atTop (nhds 0) := by
    have h := tendsto_finsetSum _ hterm
    simpa using h
  have hlim : Filter.Tendsto
      (fun n : ℕ => c i (γ i) + ∑ r ∈ (R i).erase (γ i), c i r * (r / (γ i : ℂ)) ^ n)
      Filter.atTop (nhds (c i (γ i))) := by
    have hadd : Filter.Tendsto
        (fun n : ℕ => c i (γ i) + ∑ r ∈ (R i).erase (γ i), c i r * (r / (γ i : ℂ)) ^ n)
        Filter.atTop (nhds (c i (γ i) + 0)) :=
      tendsto_const_nhds.add hsum
    simpa using hadd
  have hev : (fun n => (G i n : ℂ) / (γ i : ℂ) ^ n) =ᶠ[Filter.atTop]
      (fun n => c i (γ i) + ∑ r ∈ (R i).erase (γ i), c i r * (r / (γ i : ℂ)) ^ n) :=
    Filter.Eventually.of_forall heq
  exact Filter.Tendsto.congr' hev.symm hlim

private theorem tendsto_G_div_pow_zero {d : ℕ} {G : ℕ → ℕ → ℤ} {γ : ℕ → ℝ}
    {R : ℕ → Finset ℂ} {c : ℕ → ℂ → ℂ}
    (hG : ∀ i ∈ Finset.Icc 1 d, (∀ r ∈ R i, c i r ≠ 0) ∧
      ∀ n, (G i n : ℂ) = ∑ r ∈ R i, c i r * r ^ n)
    (hdom : ∀ i ∈ Finset.Icc 1 d, ((γ i : ℝ) : ℂ) ∈ R i ∧
      ∀ r ∈ R i, r ≠ γ i → ‖r‖ < γ i)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 d) (hpos : 0 < γ i)
    {M : ℝ} (hltM : γ i < M) (hM0 : 0 < M) :
    Filter.Tendsto (fun n => (G i n : ℂ) / (M : ℂ) ^ n) Filter.atTop (nhds 0) := by
  obtain ⟨-, hGn⟩ := hG i hi
  obtain ⟨-, hlt⟩ := hdom i hi
  have heq : ∀ n : ℕ, (G i n : ℂ) / (M : ℂ) ^ n
      = ∑ r ∈ R i, c i r * (r / (M : ℂ)) ^ n := by
    intro n
    have hterm_eq : ∀ r : ℂ, (c i r * r ^ n) * ((M : ℂ) ^ n)⁻¹
        = c i r * (r / (M : ℂ)) ^ n := by
      intro r
      rw [mul_assoc, ← div_eq_mul_inv, ← div_pow]
    rw [hGn n, div_eq_mul_inv]
    calc (∑ r ∈ R i, c i r * r ^ n) * ((M : ℂ) ^ n)⁻¹
        = ∑ r ∈ R i, (c i r * r ^ n) * ((M : ℂ) ^ n)⁻¹ := Finset.sum_mul _ _ _
      _ = ∑ r ∈ R i, c i r * (r / (M : ℂ)) ^ n :=
          Finset.sum_congr rfl (fun r _ => hterm_eq r)
  have hterm : ∀ r ∈ R i,
      Filter.Tendsto (fun n : ℕ => c i r * (r / (M : ℂ)) ^ n) Filter.atTop
        (nhds 0) := by
    intro r hr
    have hrM : ‖r‖ < M := by
      rcases eq_or_ne r ((γ i : ℝ) : ℂ) with rfl | hne
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hpos)]
        exact hltM
      · exact lt_trans (hlt r hr hne) hltM
    have hnorm : ‖r / (M : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (le_of_lt hM0), div_lt_one hM0]
      exact hrM
    have h0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
    have hmul := h0.const_mul (c i r)
    simpa using hmul
  have hlim : Filter.Tendsto (fun n : ℕ => ∑ r ∈ R i, c i r * (r / (M : ℂ)) ^ n)
      Filter.atTop (nhds 0) := by
    have h := tendsto_finsetSum _ hterm
    simpa using h
  have hev : (fun n => (G i n : ℂ) / (M : ℂ) ^ n) =ᶠ[Filter.atTop]
      (fun n => ∑ r ∈ R i, c i r * (r / (M : ℂ)) ^ n) :=
    Filter.Eventually.of_forall heq
  exact Filter.Tendsto.congr' hev.symm hlim

/-- Let $d \in \mathbb{N}$ and, for each $i \in \{1, \dots, d\}$, let
$G_i : \mathbb{N} \to \mathbb{Z}$ satisfy $G_i(n) = \sum_{r \in R_i} c_i(r) \, r^n$ for every $n$,
where $R_i \subset \mathbb{C}$ is finite and $c_i(r) \ne 0$ for $r \in R_i$, and let
$\gamma_i \in \mathbb{R}$ lie in $R_i$ with $|r| < \gamma_i$ for every
$r \in R_i \setminus \{\gamma_i\}$. Then for all $i, j \in \{1, \dots, d\}$ with $\gamma_i > 0$,
$\gamma_j > 0$ and $\gamma_i \ne \gamma_j$ there is $L \in \mathbb{C}$, $L \ne 0$, such that
$(G_i(n) - G_j(n)) / \max(\gamma_i, \gamma_j)^n \to L$ as $n \to \infty$.

Source: derived here. -/
public theorem tendsto_pair_div_pow {d : ℕ} {G : ℕ → ℕ → ℤ} {γ : ℕ → ℝ}
    {R : ℕ → Finset ℂ} {c : ℕ → ℂ → ℂ}
    (hG : ∀ i ∈ Finset.Icc 1 d, (∀ r ∈ R i, c i r ≠ 0) ∧
      ∀ n, (G i n : ℂ) = ∑ r ∈ R i, c i r * r ^ n)
    (hdom : ∀ i ∈ Finset.Icc 1 d, ((γ i : ℝ) : ℂ) ∈ R i ∧
      ∀ r ∈ R i, r ≠ γ i → ‖r‖ < γ i)
    {i j : ℕ} (hi : i ∈ Finset.Icc 1 d) (hj : j ∈ Finset.Icc 1 d)
    (hposi : 0 < γ i) (hposj : 0 < γ j) (hne : γ i ≠ γ j) :
    ∃ L : ℂ, L ≠ 0 ∧ Filter.Tendsto
      (fun n => ((G i n - G j n : ℤ) : ℂ) / ↑(max (γ i) (γ j)) ^ n)
      Filter.atTop (nhds L) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hM : max (γ i) (γ j) = γ j := max_eq_right (le_of_lt hlt)
    rw [hM]
    refine ⟨-(c j (γ j)), neg_ne_zero.mpr ((hG j hj).1 _ (hdom j hj).1), ?_⟩
    have h0 := tendsto_G_div_pow_zero hG hdom hi hposi hlt hposj
    have hc := tendsto_G_div_pow hG hdom hj hposj
    have heq : ∀ n : ℕ, ((G i n - G j n : ℤ) : ℂ) / (γ j : ℂ) ^ n
        = (G i n : ℂ) / (γ j : ℂ) ^ n - (G j n : ℂ) / (γ j : ℂ) ^ n := by
      intro n
      push_cast
      rw [sub_div]
    have hsub := h0.sub hc
    rw [zero_sub] at hsub
    have hev : (fun n => (G i n : ℂ) / (γ j : ℂ) ^ n - (G j n : ℂ) / (γ j : ℂ) ^ n)
        =ᶠ[Filter.atTop] (fun n => ((G i n - G j n : ℤ) : ℂ) / (γ j : ℂ) ^ n) :=
      Filter.Eventually.of_forall (fun n => (heq n).symm)
    exact Filter.Tendsto.congr' hev hsub
  · have hM : max (γ i) (γ j) = γ i := max_eq_left (le_of_lt hgt)
    rw [hM]
    refine ⟨c i (γ i), (hG i hi).1 _ (hdom i hi).1, ?_⟩
    have h0 := tendsto_G_div_pow_zero hG hdom hj hposj hgt hposi
    have hc := tendsto_G_div_pow hG hdom hi hposi
    have heq : ∀ n : ℕ, ((G i n - G j n : ℤ) : ℂ) / (γ i : ℂ) ^ n
        = (G i n : ℂ) / (γ i : ℂ) ^ n - (G j n : ℂ) / (γ i : ℂ) ^ n := by
      intro n
      push_cast
      rw [sub_div]
    have hsub := hc.sub h0
    rw [sub_zero] at hsub
    have hev : (fun n => (G i n : ℂ) / (γ i : ℂ) ^ n - (G j n : ℂ) / (γ i : ℂ) ^ n)
        =ᶠ[Filter.atTop] (fun n => ((G i n - G j n : ℤ) : ℂ) / (γ i : ℂ) ^ n) :=
      Filter.Eventually.of_forall (fun n => (heq n).symm)
    exact Filter.Tendsto.congr' hev hsub

/-- Let $d \in \mathbb{N}$ and, for each $i \in \{1, \dots, d\}$, let
$G_i : \mathbb{N} \to \mathbb{Z}$ satisfy $G_i(n) = \sum_{r \in R_i} c_i(r) \, r^n$ for every $n$,
where $R_i \subset \mathbb{C}$ is finite and $c_i(r) \ne 0$ for $r \in R_i$, and let
$\gamma_i \in \mathbb{R}$ lie in $R_i$ with $|r| < \gamma_i$ for every
$r \in R_i \setminus \{\gamma_i\}$. Suppose further that $d \ge 3$, $\gamma_{d-1} = \gamma_d$ and
$c_{d-1}(\gamma_{d-1}) = c_d(\gamma_d)$, and that for $i \in \{d - 1, d\}$ the number
$\delta_i \in R_i$ differs from $\gamma_i$ and satisfies $|r| < |\delta_i|$ for every
$r \in R_i \setminus \{\gamma_i, \delta_i\}$, with $|\delta_{d-1}| < |\delta_d|$. Then there is
$L \in \mathbb{C}$, $L \ne 0$, such that $(G_{d-1}(n) - G_d(n)) / \delta_d^n \to L$ as
$n \to \infty$.

Source: derived here. -/
public theorem tendsto_delta_div_pow {d : ℕ} {G : ℕ → ℕ → ℤ} {γ : ℕ → ℝ}
    {δ : ℕ → ℂ} {R : ℕ → Finset ℂ} {c : ℕ → ℂ → ℂ}
    (hG : ∀ i ∈ Finset.Icc 1 d, (∀ r ∈ R i, c i r ≠ 0) ∧
      ∀ n, (G i n : ℂ) = ∑ r ∈ R i, c i r * r ^ n)
    (hdom : ∀ i ∈ Finset.Icc 1 d, ((γ i : ℝ) : ℂ) ∈ R i ∧
      ∀ r ∈ R i, r ≠ γ i → ‖r‖ < γ i)
    (hd : 3 ≤ d)
    (hγeq : γ (d - 1) = γ d)
    (hceq : c (d - 1) (γ (d - 1)) = c d (γ d))
    (hδ : ∀ i ∈ ({d - 1, d} : Finset ℕ), δ i ∈ R i ∧ δ i ≠ γ i ∧
      ∀ r ∈ R i, r ≠ γ i → r ≠ δ i → ‖r‖ < ‖δ i‖)
    (hδlt : ‖δ (d - 1)‖ < ‖δ d‖) :
    ∃ L : ℂ, L ≠ 0 ∧ Filter.Tendsto
      (fun n => ((G (d - 1) n - G d n : ℤ) : ℂ) / (δ d) ^ n)
      Filter.atTop (nhds L) := by
  have hmem1 : d - 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmemd : d ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  obtain ⟨-, hGn1⟩ := hG (d - 1) hmem1
  obtain ⟨hc2, hGn2⟩ := hG d hmemd
  obtain ⟨hgR1, -⟩ := hdom (d - 1) hmem1
  obtain ⟨hgR2, -⟩ := hdom d hmemd
  have hm1 : d - 1 ∈ ({d - 1, d} : Finset ℕ) := Finset.mem_insert_self _ _
  have hm2 : d ∈ ({d - 1, d} : Finset ℕ) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
  obtain ⟨-, -, hltδ1⟩ := hδ (d - 1) hm1
  obtain ⟨hδm2, hδne2, hltδ2⟩ := hδ d hm2
  have hposδ : (0 : ℝ) < ‖δ d‖ := lt_of_le_of_lt (norm_nonneg _) hδlt
  have hδd0 : δ d ≠ 0 := norm_pos_iff.mp hposδ
  have hceq' : c (d - 1) ((γ d : ℝ) : ℂ) = c d ((γ d : ℝ) : ℂ) := by
    have h := hceq
    rw [hγeq] at h
    exact h
  have heq : ∀ n : ℕ, ((G (d - 1) n - G d n : ℤ) : ℂ) / (δ d) ^ n
      = -(c d (δ d)) + ((∑ r ∈ (R (d - 1)).erase (γ (d - 1)), c (d - 1) r * (r / δ d) ^ n)
        - ∑ r ∈ ((R d).erase (γ d)).erase (δ d), c d r * (r / δ d) ^ n) := by
    intro n
    have hterm_eq1 : ∀ r : ℂ, (c (d - 1) r * r ^ n) * ((δ d) ^ n)⁻¹
        = c (d - 1) r * (r / δ d) ^ n := by
      intro r
      rw [mul_assoc, ← div_eq_mul_inv, ← div_pow]
    have hterm_eq2 : ∀ r : ℂ, (c d r * r ^ n) * ((δ d) ^ n)⁻¹
        = c d r * (r / δ d) ^ n := by
      intro r
      rw [mul_assoc, ← div_eq_mul_inv, ← div_pow]
    have e1 : ((G (d - 1) n : ℤ) : ℂ) / (δ d) ^ n
        = c (d - 1) (γ (d - 1)) * (((γ (d - 1) : ℝ) : ℂ) / δ d) ^ n
          + ∑ r ∈ (R (d - 1)).erase (γ (d - 1)), c (d - 1) r * (r / δ d) ^ n := by
      rw [hGn1 n, div_eq_mul_inv]
      calc (∑ r ∈ R (d - 1), c (d - 1) r * r ^ n) * ((δ d) ^ n)⁻¹
          = ∑ r ∈ R (d - 1), (c (d - 1) r * r ^ n) * ((δ d) ^ n)⁻¹ :=
            Finset.sum_mul _ _ _
        _ = ∑ r ∈ R (d - 1), c (d - 1) r * (r / δ d) ^ n :=
            Finset.sum_congr rfl (fun r _ => hterm_eq1 r)
        _ = c (d - 1) (γ (d - 1)) * (((γ (d - 1) : ℝ) : ℂ) / δ d) ^ n
            + ∑ r ∈ (R (d - 1)).erase (γ (d - 1)), c (d - 1) r * (r / δ d) ^ n := by
            rw [← Finset.add_sum_erase _ _ hgR1]
    have hmemδ : δ d ∈ (R d).erase (γ d) := Finset.mem_erase.mpr ⟨hδne2, hδm2⟩
    have e2 : ((G d n : ℤ) : ℂ) / (δ d) ^ n
        = c d (γ d) * (((γ d : ℝ) : ℂ) / δ d) ^ n
          + (c d (δ d)
            + ∑ r ∈ ((R d).erase (γ d)).erase (δ d), c d r * (r / δ d) ^ n) := by
      rw [hGn2 n, div_eq_mul_inv]
      calc (∑ r ∈ R d, c d r * r ^ n) * ((δ d) ^ n)⁻¹
          = ∑ r ∈ R d, (c d r * r ^ n) * ((δ d) ^ n)⁻¹ := Finset.sum_mul _ _ _
        _ = ∑ r ∈ R d, c d r * (r / δ d) ^ n :=
            Finset.sum_congr rfl (fun r _ => hterm_eq2 r)
        _ = c d (γ d) * (((γ d : ℝ) : ℂ) / δ d) ^ n
            + (c d (δ d)
              + ∑ r ∈ ((R d).erase (γ d)).erase (δ d), c d r * (r / δ d) ^ n) := by
            rw [← Finset.add_sum_erase _ _ hgR2, ← Finset.add_sum_erase _ _ hmemδ]
            simp only [div_self hδd0, one_pow, mul_one]
    have eD : (((G (d - 1) n - G d n : ℤ)) : ℂ) / (δ d) ^ n
        = ((G (d - 1) n : ℤ) : ℂ) / (δ d) ^ n - ((G d n : ℤ) : ℂ) / (δ d) ^ n := by
      push_cast
      rw [sub_div]
    rw [eD, e1, e2]
    have hcancel : c (d - 1) ((γ (d - 1) : ℝ) : ℂ) * ((((γ (d - 1) : ℝ) : ℂ)) / δ d) ^ n
        = c d ((γ d : ℝ) : ℂ) * (((γ d : ℝ) : ℂ) / δ d) ^ n := by
      have hg12 : ((γ (d - 1) : ℝ) : ℂ) = ((γ d : ℝ) : ℂ) := by rw [hγeq]
      rw [hg12, hceq']
    rw [hcancel]
    ring
  have hterm1 : ∀ r ∈ (R (d - 1)).erase (γ (d - 1)),
      Filter.Tendsto (fun n : ℕ => c (d - 1) r * (r / δ d) ^ n) Filter.atTop
        (nhds 0) := by
    intro r hr
    have hrne : r ≠ ((γ (d - 1) : ℝ) : ℂ) := Finset.ne_of_mem_erase hr
    have hmem : r ∈ R (d - 1) := (Finset.mem_erase.mp hr).2
    have hrr : ‖r‖ < ‖δ d‖ := by
      rcases eq_or_ne r (δ (d - 1)) with rfl | hne2
      · exact hδlt
      · exact lt_trans (hltδ1 r hmem hrne hne2) hδlt
    have hnorm : ‖r / δ d‖ < 1 := by
      rw [norm_div, div_lt_one hposδ]
      exact hrr
    have h0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
    have hmul := h0.const_mul (c (d - 1) r)
    simpa using hmul
  have hterm2 : ∀ r ∈ ((R d).erase (γ d)).erase (δ d),
      Filter.Tendsto (fun n : ℕ => c d r * (r / δ d) ^ n) Filter.atTop (nhds 0) := by
    intro r hr
    have hrneδ : r ≠ δ d := Finset.ne_of_mem_erase hr
    have hmem' : r ∈ (R d).erase (γ d) := (Finset.mem_erase.mp hr).2
    have hrneγ : r ≠ ((γ d : ℝ) : ℂ) := Finset.ne_of_mem_erase hmem'
    have hmem : r ∈ R d := (Finset.mem_erase.mp hmem').2
    have hrr : ‖r‖ < ‖δ d‖ := hltδ2 r hmem hrneγ hrneδ
    have hnorm : ‖r / δ d‖ < 1 := by
      rw [norm_div, div_lt_one hposδ]
      exact hrr
    have h0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
    have hmul := h0.const_mul (c d r)
    simpa using hmul
  have hS1 : Filter.Tendsto
      (fun n : ℕ => ∑ r ∈ (R (d - 1)).erase (γ (d - 1)), c (d - 1) r * (r / δ d) ^ n)
      Filter.atTop (nhds 0) := by
    have h := tendsto_finsetSum _ hterm1
    simpa using h
  have hS2 : Filter.Tendsto
      (fun n : ℕ => ∑ r ∈ ((R d).erase (γ d)).erase (δ d), c d r * (r / δ d) ^ n)
      Filter.atTop (nhds 0) := by
    have h := tendsto_finsetSum _ hterm2
    simpa using h
  have hlim : Filter.Tendsto (fun n : ℕ => -(c d (δ d)) +
      ((∑ r ∈ (R (d - 1)).erase (γ (d - 1)), c (d - 1) r * (r / δ d) ^ n)
        - ∑ r ∈ ((R d).erase (γ d)).erase (δ d), c d r * (r / δ d) ^ n))
      Filter.atTop (nhds (-(c d (δ d)))) := by
    have hdiff := hS1.sub hS2
    have hadd : Filter.Tendsto (fun n : ℕ => -(c d (δ d)) +
        ((∑ r ∈ (R (d - 1)).erase (γ (d - 1)), c (d - 1) r * (r / δ d) ^ n)
          - ∑ r ∈ ((R d).erase (γ d)).erase (δ d), c d r * (r / δ d) ^ n))
        Filter.atTop (nhds (-(c d (δ d)) + (0 - 0))) :=
      tendsto_const_nhds.add hdiff
    simpa using hadd
  refine ⟨-(c d (δ d)), neg_ne_zero.mpr (hc2 _ hδm2), ?_⟩
  have hev : (fun n => -(c d (δ d)) +
      ((∑ r ∈ (R (d - 1)).erase (γ (d - 1)), c (d - 1) r * (r / δ d) ^ n)
        - ∑ r ∈ ((R d).erase (γ d)).erase (δ d), c d r * (r / δ d) ^ n))
      =ᶠ[Filter.atTop] (fun n => ((G (d - 1) n - G d n : ℤ) : ℂ) / (δ d) ^ n) :=
    Filter.Eventually.of_forall (fun n => (heq n).symm)
  exact Filter.Tendsto.congr' hev hlim

/-- Let $q : \mathbb{N} \to \mathbb{Z}$ and let $u, L \in \mathbb{C}$ be nonzero with
$q(n) / u^n \to L$ as $n \to \infty$. Then $|u| \ge 1$, and there is $N \in \mathbb{N}$ such that
for every $n \ge N$, $|q(n)| \ge \tfrac{|L|}{2} |u|^n$, $q(n) \ne 0$ and $|q(n)| \ge 1$.

Source: derived here. -/
public theorem exp_lower_of_tendsto {q : ℕ → ℤ} {u L : ℂ} (hu : u ≠ 0)
    (hL : L ≠ 0)
    (h : Filter.Tendsto (fun n => (q n : ℂ) / u ^ n) Filter.atTop (nhds L)) :
    (∃ N : ℕ, ∀ n ≥ N, (‖L‖ / 2) * ‖u‖ ^ n ≤ |(q n : ℝ)| ∧ q n ≠ 0 ∧
      (1 : ℝ) ≤ |(q n : ℝ)|) ∧ 1 ≤ ‖u‖ := by
  have hLpos : (0 : ℝ) < ‖L‖ := norm_pos_iff.mpr hL
  have hupos : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu
  have hnorm_eq : ∀ n : ℕ, ‖((q n : ℤ) : ℂ)‖ = |(q n : ℝ)| := by
    intro n
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_tend : Filter.Tendsto (fun n => ‖((q n : ℤ) : ℂ) / u ^ n‖) Filter.atTop
      (nhds ‖L‖) := h.norm
  have hev : ∀ᶠ n in Filter.atTop, (‖L‖ / 2) * ‖u‖ ^ n ≤ |(q n : ℝ)| := by
    have hlt := hnorm_tend.eventually_const_lt (half_lt_self hLpos)
    filter_upwards [hlt] with n hn
    rw [norm_div, norm_pow] at hn
    have hpos : (0 : ℝ) < ‖u‖ ^ n := pow_pos hupos n
    have hlt' := (lt_div_iff₀ hpos).mp hn
    rw [← hnorm_eq n]
    exact le_of_lt hlt'
  have hev1 : ∀ᶠ n in Filter.atTop, (‖L‖ / 2) * ‖u‖ ^ n ≤ |(q n : ℝ)| ∧ q n ≠ 0 ∧
      (1 : ℝ) ≤ |(q n : ℝ)| := by
    filter_upwards [hev] with n hn
    have hpos : (0 : ℝ) < (‖L‖ / 2) * ‖u‖ ^ n :=
      mul_pos (half_pos hLpos) (pow_pos hupos n)
    have hneR : (q n : ℝ) ≠ 0 := abs_pos.mp (lt_of_lt_of_le hpos hn)
    have hne : q n ≠ 0 := by simpa using hneR
    refine ⟨hn, hne, ?_⟩
    have h1 : (1 : ℤ) ≤ |q n| := Int.one_le_abs hne
    have h1r : ((1 : ℤ) : ℝ) ≤ ((|q n| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa using h1r
  have hbase : 1 ≤ ‖u‖ := by
    by_contra hcon
    have hlt1 : ‖u‖ < 1 := lt_of_not_ge hcon
    have hpow0 : Filter.Tendsto (fun n => u ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt1
    have hmul0 : Filter.Tendsto (fun n => u ^ n * ((q n : ℂ) / u ^ n)) Filter.atTop
        (nhds (0 * L)) := hpow0.mul h
    rw [zero_mul] at hmul0
    have heq1 : ∀ n : ℕ, u ^ n * ((q n : ℂ) / u ^ n) = (q n : ℂ) := by
      intro n
      rw [mul_comm (u ^ n) _, div_mul_cancel₀ _ (pow_ne_zero n hu)]
    have heq : (fun n => u ^ n * ((q n : ℂ) / u ^ n)) =ᶠ[Filter.atTop]
        (fun n => ((q n : ℤ) : ℂ)) :=
      Filter.Eventually.of_forall heq1
    have hzero : Filter.Tendsto (fun n => ((q n : ℤ) : ℂ)) Filter.atTop (nhds 0) :=
      Filter.Tendsto.congr' heq hmul0
    have hnorm0 := hzero.norm
    rw [norm_zero] at hnorm0
    have hltU := hnorm0.eventually_lt_const zero_lt_one
    have hboth := hev1.and hltU
    obtain ⟨n, ⟨⟨-, -, h1⟩, hlt⟩⟩ := hboth.exists
    rw [hnorm_eq n] at hlt
    linarith [h1, hlt]
  exact ⟨Filter.eventually_atTop.mp hev1, hbase⟩

private theorem tendsto_offset_of_pair_bounds {d : ℕ} {G : ℕ → ℕ → ℤ}
    {γ : ℕ → ℝ} {δ : ℕ → ℂ} {α : ℕ → ℕ → ℝ} {Nα : ℕ}
    (hd : 3 ≤ d)
    (hNα : ∀ n ≥ Nα, ∀ i ∈ Finset.Icc 1 d,
      ∏ k ∈ Finset.Icc 1 d, (α n i - G k n) = 1 ∧ |α n i - G i n| < 1 / 2)
    (hγ1 : ∀ i ∈ Finset.Icc 1 d, 1 ≤ γ i)
    (hM1 : ∀ i ∈ Finset.Icc 1 d, ∀ j ∈ Finset.Icc 1 d, i ≠ j →
      ({i, j} : Finset ℕ) ≠ {d - 1, d} → 1 < max (γ i) (γ j))
    (hBge : 1 ≤ ‖δ d‖)
    (hpair : ∀ p ∈ Finset.Icc 1 d ×ˢ Finset.Icc 1 d, ∃ cc > 0, ∃ N : ℕ, ∀ n ≥ N,
      (p.1 ≠ p.2 →
        ((({p.1, p.2} : Finset ℕ) = {d - 1, d} →
            cc * ‖δ d‖ ^ n ≤ |α n p.1 - G p.2 n|) ∧
          (({p.1, p.2} : Finset ℕ) ≠ {d - 1, d} →
            cc * max (γ p.1) (γ p.2) ^ n ≤ |α n p.1 - α n p.2| ∧
            cc * max (γ p.1) (γ p.2) ^ n ≤ |α n p.1 - G p.2 n|))))
    {i₀ : ℕ} (hi₀ : i₀ ∈ ({d - 1, d} : Finset ℕ)) :
    Filter.Tendsto (fun n => α n i₀ - ((G i₀ n : ℤ) : ℝ)) Filter.atTop (nhds 0) := by
  have hmem1 : d - 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmemd : d ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have h1s : 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hi₀eq : i₀ = d - 1 ∨ i₀ = d := by simpa using hi₀
  have hi₀s : i₀ ∈ Finset.Icc 1 d := by
    rcases hi₀eq with h | h
    · rw [h]; exact hmem1
    · rw [h]; exact hmemd
  have hi₀1 : i₀ ≠ 1 := by
    rcases hi₀eq with h | h <;> omega
  have hpair_ne_1 : ({i₀, 1} : Finset ℕ) ≠ {d - 1, d} := by
    intro hcon
    have h1mem : (1 : ℕ) ∈ ({i₀, 1} : Finset ℕ) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)
    rw [hcon] at h1mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem
    omega
  have hM1gt : 1 < max (γ i₀) (γ 1) := hM1 i₀ hi₀s 1 h1s hi₀1 hpair_ne_1
  have h1e : 1 ∈ (Finset.Icc 1 d).erase i₀ :=
    Finset.mem_erase.mpr ⟨Ne.symm hi₀1, h1s⟩
  have hene : ((Finset.Icc 1 d).erase i₀).Nonempty := ⟨1, h1e⟩
  obtain ⟨cfP, hfP⟩ := skolemize_mem hpair
  set ca : ℝ := ((Finset.Icc 1 d).erase i₀).inf' hene (fun k => (cfP (i₀, k)).1)
    with hca
  set Na : ℕ := ((Finset.Icc 1 d).erase i₀).sup (fun k => (cfP (i₀, k)).2)
    with hNa
  set Cpow : ℝ := ca ^ (((Finset.Icc 1 d).erase i₀).erase 1).card with hCpow
  set M1 : ℝ := max (γ i₀) (γ 1) with hM1def
  have hpair_mem : ∀ k ∈ (Finset.Icc 1 d).erase i₀,
      (i₀, k) ∈ Finset.Icc 1 d ×ˢ Finset.Icc 1 d := by
    intro k hk
    exact Finset.mem_product.mpr ⟨hi₀s, (Finset.mem_erase.mp hk).2⟩
  have hca_pos : 0 < ca :=
    (Finset.lt_inf'_iff hene).mpr (fun k hk => (hfP _ (hpair_mem k hk)).1)
  have hfac : ∀ k ∈ (Finset.Icc 1 d).erase i₀, ∀ n ≥ max Nα Na,
      ca ≤ |α n i₀ - G k n| := by
    intro k hk n hn
    have hnα : Nα ≤ n := by omega
    have hkle : (cfP (i₀, k)).2 ≤ Na := by
      rw [hNa]
      exact Finset.le_sup (f := fun k => (cfP (i₀, k)).2) hk
    have hNan : Na ≤ n := by omega
    have hnk : (cfP (i₀, k)).2 ≤ n := le_trans hkle hNan
    have hP := (hfP _ (hpair_mem k hk)).2 n hnk
    dsimp only at hP
    have hik : i₀ ≠ k := Ne.symm (Finset.ne_of_mem_erase hk)
    have hcases := hP hik
    have hca_le : ca ≤ (cfP (i₀, k)).1 := Finset.inf'_le _ hk
    by_cases hpair_eq : ({i₀, k} : Finset ℕ) = {d - 1, d}
    · have hbnd := hcases.1 hpair_eq
      have hB1n : (1 : ℝ) ≤ ‖δ d‖ ^ n := one_le_pow₀ hBge
      have hnn : (0 : ℝ) ≤ ‖δ d‖ ^ n := pow_nonneg (norm_nonneg _) n
      have hmul := mul_le_mul_of_nonneg_right hca_le hnn
      have hge := le_mul_of_one_le_right (le_of_lt hca_pos) hB1n
      linarith [hmul, hge, hbnd]
    · have hbnd := (hcases.2 hpair_eq).2
      have hMge1 : (1 : ℝ) ≤ max (γ i₀) (γ k) :=
        le_max_iff.mpr (Or.inl (hγ1 i₀ hi₀s))
      have hM1n : (1 : ℝ) ≤ max (γ i₀) (γ k) ^ n := one_le_pow₀ hMge1
      have hnn : (0 : ℝ) ≤ max (γ i₀) (γ k) ^ n :=
        pow_nonneg (le_max_iff.mpr (Or.inl (le_trans zero_le_one (hγ1 i₀ hi₀s)))) n
      have hmul := mul_le_mul_of_nonneg_right hca_le hnn
      have hge := le_mul_of_one_le_right (le_of_lt hca_pos) hM1n
      linarith [hmul, hge, hbnd]
  have hgrow : ∀ n ≥ max Nα Na, ca * M1 ^ n ≤ |α n i₀ - G 1 n| := by
    intro n hn
    have hkle : (cfP (i₀, 1)).2 ≤ Na := by
      rw [hNa]
      exact Finset.le_sup (f := fun k => (cfP (i₀, k)).2) h1e
    have hNan : Na ≤ n := by omega
    have hnk : (cfP (i₀, 1)).2 ≤ n := le_trans hkle hNan
    have hP := (hfP _ (hpair_mem 1 h1e)).2 n hnk
    dsimp only at hP
    have hcases := (hP hi₀1).2 hpair_ne_1
    have hca_le : ca ≤ (cfP (i₀, 1)).1 := Finset.inf'_le _ h1e
    have hM1pos : (0 : ℝ) < M1 := by rw [hM1def]; exact lt_trans zero_lt_one hM1gt
    have hnn : (0 : ℝ) ≤ M1 ^ n := pow_nonneg (le_of_lt hM1pos) n
    have hmul := mul_le_mul_of_nonneg_right hca_le hnn
    have hcases' : (cfP (i₀, 1)).1 * max (γ i₀) (γ 1) ^ n ≤ |α n i₀ - G 1 n| :=
      hcases.2
    rw [← hM1def] at hcases'
    linarith [hmul, hcases']
  have hCpow_pos : (0 : ℝ) < Cpow := by
    rw [hCpow]
    exact pow_pos hca_pos _
  have hprod : ∀ n ≥ max Nα Na, (ca * M1 ^ n) * Cpow
      ≤ ∏ k ∈ (Finset.Icc 1 d).erase i₀, |α n i₀ - G k n| := by
    intro n hn
    rw [← Finset.mul_prod_erase _ _ h1e]
    have hrest : Cpow ≤ ∏ k ∈ ((Finset.Icc 1 d).erase i₀).erase 1, |α n i₀ - G k n| := by
      rw [hCpow, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun k _ => le_of_lt hca_pos)
        (fun k hk => hfac k (Finset.mem_of_mem_erase hk) n hn)
    have hf1 := hgrow n hn
    have hCpow0 : (0 : ℝ) ≤ Cpow := le_of_lt hCpow_pos
    exact mul_le_mul hf1 hrest hCpow0 (abs_nonneg _)
  have htop1 := tendsto_pow_atTop_atTop_of_one_lt hM1gt
  have hlim' : Filter.Tendsto (fun n : ℕ => 1 / ((ca * M1 ^ n) * Cpow))
      Filter.atTop (nhds 0) := by
    have hM1' : Filter.Tendsto (fun n : ℕ => M1 ^ n) Filter.atTop Filter.atTop := by
      rw [hM1def]
      exact htop1
    have h1 : Filter.Tendsto (fun n : ℕ => ca * M1 ^ n) Filter.atTop Filter.atTop :=
      hM1'.const_mul_atTop hca_pos
    have h2 : Filter.Tendsto (fun n : ℕ => Cpow * (ca * M1 ^ n)) Filter.atTop
        Filter.atTop :=
      h1.const_mul_atTop hCpow_pos
    have hevm : (fun n : ℕ => Cpow * (ca * M1 ^ n)) =ᶠ[Filter.atTop]
        (fun n : ℕ => (ca * M1 ^ n) * Cpow) :=
      Filter.Eventually.of_forall (fun n => mul_comm _ _)
    have htop := Filter.Tendsto.congr' hevm h2
    have hlim0 : Filter.Tendsto (fun n : ℕ => ((ca * M1 ^ n) * Cpow)⁻¹) Filter.atTop
        (nhds 0) :=
      tendsto_inv_atTop_zero.comp htop
    simpa only [one_div] using hlim0
  refine squeeze_zero_norm' ?_ hlim'
  filter_upwards [Filter.eventually_ge_atTop (max Nα Na)] with n hn
  have hnα : Nα ≤ n := by omega
  have hpe := (hNα n hnα i₀ hi₀s).1
  have hpeel : (α n i₀ - ((G i₀ n : ℤ) : ℝ))
      * ∏ k ∈ (Finset.Icc 1 d).erase i₀, (α n i₀ - G k n)
      = ∏ k ∈ Finset.Icc 1 d, (α n i₀ - G k n) :=
    Finset.mul_prod_erase _ (fun k => α n i₀ - ((G k n : ℤ) : ℝ)) hi₀s
  rw [hpe] at hpeel
  have habs : |α n i₀ - ((G i₀ n : ℤ) : ℝ)|
      * ∏ k ∈ (Finset.Icc 1 d).erase i₀, |α n i₀ - G k n| = 1 := by
    have h := congrArg abs hpeel
    rw [abs_mul, Finset.abs_prod] at h
    simpa using h
  have hProdLe := hprod n hn
  have hM1pos : (0 : ℝ) < M1 := by rw [hM1def]; exact lt_trans zero_lt_one hM1gt
  have hposM : (0 : ℝ) < M1 ^ n := pow_pos hM1pos n
  have hposC : (0 : ℝ) < (ca * M1 ^ n) * Cpow :=
    mul_pos (mul_pos hca_pos hposM) hCpow_pos
  have hProdPos : (0 : ℝ) < ∏ k ∈ (Finset.Icc 1 d).erase i₀, |α n i₀ - G k n| :=
    lt_of_lt_of_le hposC hProdLe
  have hoff_eq : |α n i₀ - ((G i₀ n : ℤ) : ℝ)|
      = 1 / ∏ k ∈ (Finset.Icc 1 d).erase i₀, |α n i₀ - G k n| := by
    rw [eq_div_iff (ne_of_gt hProdPos)]
    exact habs
  rw [Real.norm_eq_abs, hoff_eq]
  exact one_div_le_one_div_of_le hposC hProdLe

end SplitThueRecurrence

open SplitThueRecurrence

@[expose] public section

/-- **Split Thue recurrence family.** Let $d \in \mathbb{N}$, let $G_i(n)$ be integers for
$i, n \in \mathbb{N}$, and let $\gamma_i \in \mathbb{R}$ and $\delta_i \in \mathbb{C}$ for
$i \in \mathbb{N}$. Then $(d, G, \gamma, \delta)$ is a split Thue recurrence family when $d \ge 3$
and there are finite sets $R_i \subseteq \mathbb{C}$ and complex numbers $c_i(r)$
($i \in \mathbb{N}$, $r \in \mathbb{C}$) such that: for every $1 \le i \le d$, $c_i(r) \ne 0$
for all $r \in R_i$, $G_i(n) = \sum_{r \in R_i} c_i(r) r^n$ for all $n$, $\gamma_i \in R_i$,
and $|r| < \gamma_i$ for all $r \in R_i$ with $r \ne \gamma_i$; $\gamma_1 \ge 0$, $\gamma$ is
strictly increasing on $\{1, \dots, d - 1\}$, and $\gamma_{d-1} = \gamma_d$;
$c_{d-1}(\gamma_{d-1}) = c_d(\gamma_d)$; for $i \in \{d - 1, d\}$, $\delta_i \in R_i$,
$\delta_i \ne \gamma_i$, and $|r| < |\delta_i|$ for all $r \in R_i$ other than $\gamma_i$ and
$\delta_i$; and $|\delta_{d-1}| < |\delta_d| < \gamma_{d-2}$ and
$\gamma_{d-2}^2 < \gamma_d |\delta_d|$.

In words: each $G_i$ is a simple linear recurrence with dominant root $\gamma_i$, the sequences
$G_{d-1}$ and $G_d$ share their dominant root and its coefficient, and $\delta_{d-1}$, $\delta_d$
are their second dominant roots.

Source: Tobias Hilgart, *On Split Families of Thue Equations with Linear Recurrence Sequences as
Factors*, INTEGERS 25 (2025), Article A35, Theorem 1 (conditions 1-3); dominant roots taken real and
nonnegative as in
the paper's standing assumption after Corollary 1. -/
public def IsSplitThueRecurrenceFamily (d : ℕ) (G : ℕ → ℕ → ℤ) (γ : ℕ → ℝ) (δ : ℕ → ℂ) :
    Prop :=
  3 ≤ d ∧ ∃ (R : ℕ → Finset ℂ) (c : ℕ → ℂ → ℂ),
    (∀ i ∈ Finset.Icc 1 d, (∀ r ∈ R i, c i r ≠ 0) ∧
      ∀ n, (G i n : ℂ) = ∑ r ∈ R i, c i r * r ^ n) ∧
    (∀ i ∈ Finset.Icc 1 d, ((γ i : ℝ) : ℂ) ∈ R i ∧ ∀ r ∈ R i, r ≠ γ i → ‖r‖ < γ i) ∧
    0 ≤ γ 1 ∧ StrictMonoOn γ (Set.Icc 1 (d - 1)) ∧ γ (d - 1) = γ d ∧
    c (d - 1) (γ (d - 1)) = c d (γ d) ∧
    (∀ i ∈ ({d - 1, d} : Finset ℕ), δ i ∈ R i ∧ δ i ≠ γ i ∧
      ∀ r ∈ R i, r ≠ γ i → r ≠ δ i → ‖r‖ < ‖δ i‖) ∧
    ‖δ (d - 1)‖ < ‖δ d‖ ∧ ‖δ d‖ < γ (d - 2) ∧ γ (d - 2) ^ 2 < γ d * ‖δ d‖

/-- **Growth of the roots of a split Thue family.** Let $(d, G, \gamma, \delta)$ be a split Thue
recurrence family with $\gamma_1 > 0$. Let $\alpha_i(n)$ ($i, n \in \mathbb{N}$) be reals for which
there is $N$ such that for all $n \ge N$ and $1 \le i \le d$,
$\prod_{k=1}^{d} (\alpha_i(n) - G_k(n)) = 1$
and $|\alpha_i(n) - G_i(n)| < 1/2$. Then there are $c > 0$ and $N'$ such that for all $n \ge N'$
and $1 \le i \le d$ we have $|\alpha_i(n)| \ge c \gamma_i^n$, and for every $1 \le j \le d$ with
$j \ne i$ both $|\alpha_i(n) - \alpha_j(n)|$ and $|\alpha_i(n) - G_j(n)|$ are at least
$c |\delta_d|^n$ if $\{i, j\} = \{d - 1, d\}$, and at least $c \max(\gamma_i, \gamma_j)^n$
otherwise.

Source: Tobias Hilgart, *On Split Families of Thue Equations with Linear Recurrence Sequences as
Factors*, INTEGERS 25 (2025), Article A35, Lemma 2 (`integers-2025-A35-lem-2`), including its last
sentence (the same
bounds with `α⁽ʲ⁾` replaced by `G j n`). `Ω` is the paper's lower bound
`|f n| ≥ c * g n` for large `n`. -/
public theorem splitThue_recurrence_roots_growth {d : ℕ} {G : ℕ → ℕ → ℤ}
    {γ : ℕ → ℝ} {δ : ℕ → ℂ} (hF : IsSplitThueRecurrenceFamily d G γ δ)
    (hγ₁ : 0 < γ 1)
    (α : ℕ → ℕ → ℝ) (hα : ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Icc 1 d,
      ∏ k ∈ Finset.Icc 1 d, (α n i - G k n) = 1 ∧ |α n i - G i n| < 1 / 2) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Icc 1 d,
      c * γ i ^ n ≤ |α n i| ∧ ∀ j ∈ Finset.Icc 1 d, j ≠ i →
        (({i, j} : Finset ℕ) = {d - 1, d} →
          c * ‖δ d‖ ^ n ≤ |α n i - α n j| ∧ c * ‖δ d‖ ^ n ≤ |α n i - G j n|) ∧
        (({i, j} : Finset ℕ) ≠ {d - 1, d} →
          c * max (γ i) (γ j) ^ n ≤ |α n i - α n j| ∧
            c * max (γ i) (γ j) ^ n ≤ |α n i - G j n|) := by
  obtain ⟨hd3, R, c, hG, hdom, -, hmono, hγeq, hceq, hδ, hδlt, -, -⟩ := hF
  obtain ⟨Nα, hNα⟩ := hα
  have hpos : ∀ i ∈ Finset.Icc 1 d, 0 < γ i :=
    fun i hi => pos_gamma_of_mem hγ₁ hmono hγeq hd3 hi
  have hmem1 : d - 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmemd : d ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsingle : ∀ i ∈ Finset.Icc 1 d,
      (∃ N : ℕ, ∀ n ≥ N, (‖c i (γ i)‖ / 2) * γ i ^ n ≤ |(G i n : ℝ)| ∧
        G i n ≠ 0 ∧ (1 : ℝ) ≤ |(G i n : ℝ)|) ∧ 1 ≤ γ i := by
    intro i hi
    have htend := tendsto_G_div_pow hG hdom hi (hpos i hi)
    have hu : ((γ i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos i hi).ne'
    have hL : c i ((γ i : ℝ) : ℂ) ≠ 0 := (hG i hi).1 _ (hdom i hi).1
    obtain ⟨hex, hbase⟩ := exp_lower_of_tendsto hu hL htend
    have huγ : ‖((γ i : ℝ) : ℂ)‖ = γ i := Complex.norm_of_nonneg (hpos i hi).le
    rw [huγ] at hex hbase
    exact ⟨hex, hbase⟩
  have hA : ∀ i ∈ Finset.Icc 1 d, ∃ cc > 0, ∃ N : ℕ, ∀ n ≥ N,
      cc * γ i ^ n ≤ |α n i| := by
    intro i hi
    obtain ⟨⟨N1, hN1⟩, -⟩ := hsingle i hi
    have hc0 : c i ((γ i : ℝ) : ℂ) ≠ 0 := (hG i hi).1 _ (hdom i hi).1
    have hLpos : (0 : ℝ) < ‖c i ((γ i : ℝ) : ℂ)‖ := norm_pos_iff.mpr hc0
    refine ⟨‖c i ((γ i : ℝ) : ℂ)‖ / 4, by linarith, max Nα N1, fun n hn => ?_⟩
    have hnα : Nα ≤ n := by omega
    have hn1 : N1 ≤ n := by omega
    obtain ⟨hb, -, h1⟩ := hN1 n hn1
    obtain ⟨-, hoff⟩ := hNα n hnα i hi
    have htri0 := abs_sub_le_of_offset (a := α n i) (u := ((G i n : ℤ) : ℝ))
      (v := 0) hoff
    rw [sub_zero, sub_zero] at htri0
    linarith [hb, htri0, h1]
  have hB1 : ∀ i ∈ Finset.Icc 1 d, ∀ j ∈ Finset.Icc 1 d, i ≠ j →
      ({i, j} : Finset ℕ) ≠ {d - 1, d} →
      ∃ cc > 0, ∃ N : ℕ, ∀ n ≥ N,
        cc * max (γ i) (γ j) ^ n ≤ |α n i - α n j| ∧
        cc * max (γ i) (γ j) ^ n ≤ |α n i - G j n| := by
    intro i hi j hj hij hpair
    have hγne := gamma_ne_of_pair_ne hmono hγeq hd3 hi hj hij hpair
    obtain ⟨L, hL0, htend⟩ :=
      tendsto_pair_div_pow hG hdom hi hj (hpos i hi) (hpos j hj) hγne
    have hM0 : 0 < max (γ i) (γ j) := lt_max_iff.mpr (Or.inl (hpos i hi))
    have hu : ((max (γ i) (γ j) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM0.ne'
    obtain ⟨hex, hMge⟩ := exp_lower_of_tendsto hu hL0 htend
    have huM : ‖((max (γ i) (γ j) : ℝ) : ℂ)‖ = max (γ i) (γ j) :=
      Complex.norm_of_nonneg hM0.le
    rw [huM] at hex hMge
    have hM1 : 1 < max (γ i) (γ j) :=
      max_gt_one_of_pair_ne hmono hγeq hd3 (fun i hi => (hsingle i hi).2) hi hj hij
        hpair
    have hLpos : (0 : ℝ) < ‖L‖ := norm_pos_iff.mpr hL0
    have hLne : (‖L‖ : ℝ) ≠ 0 := ne_of_gt hLpos
    have htop := tendsto_pow_atTop_atTop_of_one_lt hM1
    have hge := htop.eventually_ge_atTop (4 / ‖L‖)
    obtain ⟨NΔ, hNΔ⟩ := hex
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hge
    refine ⟨‖L‖ / 4, by linarith, max Nα (max NΔ N2), fun n hn => ?_⟩
    have hnα : Nα ≤ n := by omega
    have hnΔ : NΔ ≤ n := by omega
    have hn2 : N2 ≤ n := by omega
    obtain ⟨hb, -, -⟩ := hNΔ n hnΔ
    have hthr : 4 / ‖L‖ ≤ max (γ i) (γ j) ^ n := hN2 n hn2
    have hoffi := (hNα n hnα i hi).2
    have hoffj := (hNα n hnα j hj).2
    have htriα := abs_sub_le_of_offsets (a := α n i) (b := α n j)
      (u := ((G i n : ℤ) : ℝ)) (v := ((G j n : ℤ) : ℝ)) hoffi hoffj
    have htriG := abs_sub_le_of_offset (a := α n i) (u := ((G i n : ℤ) : ℝ))
      (v := ((G j n : ℤ) : ℝ)) hoffi
    have hb' : (‖L‖ / 2) * max (γ i) (γ j) ^ n
        ≤ |((G i n : ℤ) : ℝ) - ((G j n : ℤ) : ℝ)| := by
      have hcast : (((G i n - G j n : ℤ)) : ℝ)
          = ((G i n : ℤ) : ℝ) - ((G j n : ℤ) : ℝ) :=
        Int.cast_sub _ _
      rw [← hcast]
      exact hb
    have h1 : (1 : ℝ) ≤ (‖L‖ / 4) * max (γ i) (γ j) ^ n := by
      have hnn : (0 : ℝ) ≤ ‖L‖ / 4 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hthr hnn
      have heq : (‖L‖ / 4) * (4 / ‖L‖) = 1 := by field_simp
      rw [heq] at hmul
      exact hmul
    constructor
    · linarith [hb', htriα, h1]
    · linarith [hb', htriG, h1]
  obtain ⟨Lδ, hLδ0, htendδ⟩ :=
    tendsto_delta_div_pow hG hdom hd3 hγeq hceq hδ hδlt
  have hBpos : (0 : ℝ) < ‖δ d‖ := lt_of_le_of_lt (norm_nonneg _) hδlt
  have huδ : δ d ≠ 0 := norm_pos_iff.mp hBpos
  obtain ⟨hexδ, hBge⟩ := exp_lower_of_tendsto huδ hLδ0 htendδ
  have hB2a : ∃ cc > 0, ∃ N : ℕ, ∀ n ≥ N,
      cc * ‖δ d‖ ^ n ≤ |α n (d - 1) - G d n| ∧
      cc * ‖δ d‖ ^ n ≤ |α n d - G (d - 1) n| := by
    obtain ⟨Nδ, hNδ⟩ := hexδ
    have hLδpos : (0 : ℝ) < ‖Lδ‖ := norm_pos_iff.mpr hLδ0
    have hLδne : (‖Lδ‖ : ℝ) ≠ 0 := ne_of_gt hLδpos
    rcases eq_or_lt_of_le hBge with hBeq | hBgt
    · refine ⟨1 / 2, by norm_num, max Nα Nδ, fun n hn => ?_⟩
      have hnα : Nα ≤ n := by omega
      have hnδ : Nδ ≤ n := by omega
      obtain ⟨-, -, h1⟩ := hNδ n hnδ
      have hoff1 := (hNα n hnα (d - 1) hmem1).2
      have hoff2 := (hNα n hnα d hmemd).2
      have htri1 := abs_sub_le_of_offset (a := α n (d - 1))
        (u := ((G (d - 1) n : ℤ) : ℝ)) (v := ((G d n : ℤ) : ℝ)) hoff1
      have htri2 := abs_sub_le_of_offset (a := α n d) (u := ((G d n : ℤ) : ℝ))
        (v := ((G (d - 1) n : ℤ) : ℝ)) hoff2
      have hDcast : (((G (d - 1) n - G d n : ℤ)) : ℝ)
          = ((G (d - 1) n : ℤ) : ℝ) - ((G d n : ℤ) : ℝ) :=
        Int.cast_sub _ _
      rw [← hBeq, one_pow, mul_one]
      constructor
      · rw [← hDcast] at htri1
        linarith [h1, htri1]
      · have hcomm : |((G d n : ℤ) : ℝ) - ((G (d - 1) n : ℤ) : ℝ)|
            = |((G (d - 1) n : ℤ) : ℝ) - ((G d n : ℤ) : ℝ)| :=
          abs_sub_comm _ _
        rw [hcomm, ← hDcast] at htri2
        linarith [h1, htri2]
    · have htop := tendsto_pow_atTop_atTop_of_one_lt hBgt
      have hge := htop.eventually_ge_atTop (2 / ‖Lδ‖)
      obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hge
      refine ⟨‖Lδ‖ / 4, by linarith, max Nα (max Nδ N2), fun n hn => ?_⟩
      have hnα : Nα ≤ n := by omega
      have hnδ : Nδ ≤ n := by omega
      have hn2 : N2 ≤ n := by omega
      obtain ⟨hb, -, -⟩ := hNδ n hnδ
      have hthr : 2 / ‖Lδ‖ ≤ ‖δ d‖ ^ n := hN2 n hn2
      have hoff1 := (hNα n hnα (d - 1) hmem1).2
      have hoff2 := (hNα n hnα d hmemd).2
      have htri1 := abs_sub_le_of_offset (a := α n (d - 1))
        (u := ((G (d - 1) n : ℤ) : ℝ)) (v := ((G d n : ℤ) : ℝ)) hoff1
      have htri2 := abs_sub_le_of_offset (a := α n d) (u := ((G d n : ℤ) : ℝ))
        (v := ((G (d - 1) n : ℤ) : ℝ)) hoff2
      have hDcast : (((G (d - 1) n - G d n : ℤ)) : ℝ)
          = ((G (d - 1) n : ℤ) : ℝ) - ((G d n : ℤ) : ℝ) :=
        Int.cast_sub _ _
      have hcomm : |((G d n : ℤ) : ℝ) - ((G (d - 1) n : ℤ) : ℝ)|
          = |((G (d - 1) n : ℤ) : ℝ) - ((G d n : ℤ) : ℝ)| :=
        abs_sub_comm _ _
      rw [← hDcast] at htri1
      rw [hcomm, ← hDcast] at htri2
      have hb' : (‖Lδ‖ / 2) * ‖δ d‖ ^ n
          ≤ |(((G (d - 1) n - G d n : ℤ)) : ℝ)| := hb
      have h1 : (1 / 2 : ℝ) ≤ (‖Lδ‖ / 4) * ‖δ d‖ ^ n := by
        have hnn : (0 : ℝ) ≤ ‖Lδ‖ / 4 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hthr hnn
        have heq : (‖Lδ‖ / 4) * (2 / ‖Lδ‖) = 1 / 2 := by field_simp; ring
        rw [heq] at hmul
        exact hmul
      constructor
      · linarith [hb', htri1, h1]
      · linarith [hb', htri2, h1]
  have hPair : ∀ p ∈ Finset.Icc 1 d ×ˢ Finset.Icc 1 d, ∃ cc > 0, ∃ N : ℕ, ∀ n ≥ N,
      (p.1 ≠ p.2 →
        ((({p.1, p.2} : Finset ℕ) = {d - 1, d} →
            cc * ‖δ d‖ ^ n ≤ |α n p.1 - G p.2 n|) ∧
          (({p.1, p.2} : Finset ℕ) ≠ {d - 1, d} →
            cc * max (γ p.1) (γ p.2) ^ n ≤ |α n p.1 - α n p.2| ∧
            cc * max (γ p.1) (γ p.2) ^ n ≤ |α n p.1 - G p.2 n|))) := by
    intro p hp
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    by_cases hij : p.1 = p.2
    · exact ⟨1, by norm_num, 0, fun n _ hne => absurd hij hne⟩
    · by_cases hpair : ({p.1, p.2} : Finset ℕ) = {d - 1, d}
      · obtain ⟨c2a, hc2a, N2a, h2a⟩ := hB2a
        refine ⟨c2a, hc2a, N2a, fun n hn _ => ⟨fun heq => ?_, fun hne2 => absurd hpair hne2⟩⟩
        rcases order_of_pair_eq heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          exact (h2a n hn).1
        · rw [h1, h2]
          exact (h2a n hn).2
      · obtain ⟨cc, hcc, N, hN⟩ := hB1 p.1 hi p.2 hj hij hpair
        exact ⟨cc, hcc, N, fun n hn hne =>
          ⟨fun heq => absurd heq hpair, fun _ => hN n hn⟩⟩
  have hM1fun : ∀ i ∈ Finset.Icc 1 d, ∀ j ∈ Finset.Icc 1 d, i ≠ j →
      ({i, j} : Finset ℕ) ≠ {d - 1, d} → 1 < max (γ i) (γ j) :=
    fun i hi j hj hij hpair =>
      max_gt_one_of_pair_ne hmono hγeq hd3 (fun i hi => (hsingle i hi).2) hi hj hij
        hpair
  have hγ1fun : ∀ i ∈ Finset.Icc 1 d, 1 ≤ γ i := fun i hi => (hsingle i hi).2
  have hoff1 : Filter.Tendsto (fun n => α n (d - 1) - ((G (d - 1) n : ℤ) : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_offset_of_pair_bounds hd3 hNα hγ1fun hM1fun hBge hPair
      (Finset.mem_insert_self _ _)
  have hoff2 : Filter.Tendsto (fun n => α n d - ((G d n : ℤ) : ℝ)) Filter.atTop
      (nhds 0) :=
    tendsto_offset_of_pair_bounds hd3 hNα hγ1fun hM1fun hBge hPair
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
  have hB2b : ∃ cc > 0, ∃ N : ℕ, ∀ n ≥ N,
      cc * ‖δ d‖ ^ n ≤ |α n (d - 1) - α n d| := by
    obtain ⟨Nδ, hNδ⟩ := hexδ
    have hLδpos : (0 : ℝ) < ‖Lδ‖ := norm_pos_iff.mpr hLδ0
    have hn1 := hoff1.norm
    rw [norm_zero] at hn1
    have e1 := hn1.eventually_lt_const (show (0 : ℝ) < ‖Lδ‖ / 8 by linarith)
    have hn2 := hoff2.norm
    rw [norm_zero] at hn2
    have e2 := hn2.eventually_lt_const (show (0 : ℝ) < ‖Lδ‖ / 8 by linarith)
    obtain ⟨Nε, hNε⟩ := Filter.eventually_atTop.mp (e1.and e2)
    refine ⟨‖Lδ‖ / 4, by linarith, max Nδ Nε, fun n hn => ?_⟩
    have hnδ : Nδ ≤ n := by omega
    have hnε : Nε ≤ n := by omega
    obtain ⟨hb, -, -⟩ := hNδ n hnδ
    obtain ⟨he1, he2⟩ := hNε n hnε
    rw [Real.norm_eq_abs] at he1 he2
    have hDcast : (((G (d - 1) n - G d n : ℤ)) : ℝ)
        = ((G (d - 1) n : ℤ) : ℝ) - ((G d n : ℤ) : ℝ) :=
      Int.cast_sub _ _
    have hb' : (‖Lδ‖ / 2) * ‖δ d‖ ^ n
        ≤ |((G (d - 1) n : ℤ) : ℝ) - ((G d n : ℤ) : ℝ)| := by
      rw [← hDcast]
      exact hb
    have htri : |((G (d - 1) n : ℤ) : ℝ) - ((G d n : ℤ) : ℝ)| - |α n (d - 1) - α n d|
        ≤ |α n (d - 1) - ((G (d - 1) n : ℤ) : ℝ)|
          + |α n d - ((G d n : ℤ) : ℝ)| := by
      have h := abs_abs_sub_abs_le_abs_sub (α n (d - 1) - α n d)
        (((G (d - 1) n : ℤ) : ℝ) - ((G d n : ℤ) : ℝ))
      have h2 : |((G (d - 1) n : ℤ) : ℝ) - ((G d n : ℤ) : ℝ)| - |α n (d - 1) - α n d|
          ≤ |(α n (d - 1) - α n d)
            - (((G (d - 1) n : ℤ) : ℝ) - ((G d n : ℤ) : ℝ))| := by
        calc |((G (d - 1) n : ℤ) : ℝ) - ((G d n : ℤ) : ℝ)| - |α n (d - 1) - α n d|
              = -(|α n (d - 1) - α n d|
                - |((G (d - 1) n : ℤ) : ℝ) - ((G d n : ℤ) : ℝ)|) := by ring
          _ ≤ |(|α n (d - 1) - α n d|
              - |((G (d - 1) n : ℤ) : ℝ) - ((G d n : ℤ) : ℝ)|)| := neg_le_abs _
          _ ≤ |(α n (d - 1) - α n d)
              - (((G (d - 1) n : ℤ) : ℝ) - ((G d n : ℤ) : ℝ))| := h
      have h3 : (α n (d - 1) - α n d)
          - (((G (d - 1) n : ℤ) : ℝ) - ((G d n : ℤ) : ℝ))
          = (α n (d - 1) - ((G (d - 1) n : ℤ) : ℝ))
            + (-(α n d - ((G d n : ℤ) : ℝ))) := by
        ring
      rw [h3] at h2
      have h4 : |(α n (d - 1) - ((G (d - 1) n : ℤ) : ℝ))
          + (-(α n d - ((G d n : ℤ) : ℝ)))|
          ≤ |α n (d - 1) - ((G (d - 1) n : ℤ) : ℝ)|
            + |α n d - ((G d n : ℤ) : ℝ)| := by
        have h5 := abs_add_le (α n (d - 1) - ((G (d - 1) n : ℤ) : ℝ))
          (-(α n d - ((G d n : ℤ) : ℝ)))
        rwa [abs_neg] at h5
      linarith [h2, h4]
    have hB1n : (1 : ℝ) ≤ ‖δ d‖ ^ n := one_le_pow₀ hBge
    have hBX : ‖Lδ‖ / 4 ≤ (‖Lδ‖ / 4) * ‖δ d‖ ^ n :=
      le_mul_of_one_le_right (by linarith) hB1n
    linarith [hb', htri, he1, he2, hBX]
  obtain ⟨cfA, hfA⟩ := skolemize_mem hA
  obtain ⟨cfP, hfP⟩ := skolemize_mem hPair
  obtain ⟨c2b, hc2b, N2b, h2b⟩ := hB2b
  have hsne : (Finset.Icc 1 d).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  have hstne : (Finset.Icc 1 d ×ˢ Finset.Icc 1 d).Nonempty :=
    Finset.nonempty_product.mpr ⟨hsne, hsne⟩
  set I1 : ℝ := (Finset.Icc 1 d).inf' hsne (fun i => (cfA i).1) with hI1
  set I2 : ℝ := (Finset.Icc 1 d ×ˢ Finset.Icc 1 d).inf' hstne (fun p => (cfP p).1)
    with hI2
  set S1 : ℕ := (Finset.Icc 1 d).sup (fun i => (cfA i).2) with hS1
  set S2 : ℕ := (Finset.Icc 1 d ×ˢ Finset.Icc 1 d).sup (fun p => (cfP p).2) with hS2
  have hcI1 : min I1 (min I2 c2b) ≤ I1 := min_le_left _ _
  have hcI2 : min I1 (min I2 c2b) ≤ I2 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hc2b_le : min I1 (min I2 c2b) ≤ c2b :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hNαN : Nα ≤ max Nα (max S1 (max S2 N2b)) := le_max_left _ _
  have hS1N : S1 ≤ max Nα (max S1 (max S2 N2b)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hS2N : S2 ≤ max Nα (max S1 (max S2 N2b)) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hN2bN : N2b ≤ max Nα (max S1 (max S2 N2b)) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hcpos : (0 : ℝ) < min I1 (min I2 c2b) := by
    rw [lt_inf_iff, lt_inf_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact (Finset.lt_inf'_iff hsne).mpr (fun i hi => (hfA i hi).1)
    · exact (Finset.lt_inf'_iff hstne).mpr (fun p hp => (hfP p hp).1)
    · exact hc2b
  refine ⟨min I1 (min I2 c2b), hcpos, max Nα (max S1 (max S2 N2b)), ?_⟩
  intro n hn i hi
  have hNaA : (cfA i).2 ≤ S1 := by
    rw [hS1]
    exact Finset.le_sup (f := fun i => (cfA i).2) hi
  have hNAle : (cfA i).2 ≤ n := le_trans hNaA (le_trans hS1N hn)
  have hccA : min I1 (min I2 c2b) ≤ (cfA i).1 :=
    le_trans hcI1 (Finset.inf'_le _ hi)
  have hAi := hfA i hi
  have hpowA : (0 : ℝ) ≤ γ i ^ n := pow_nonneg (le_of_lt (hpos i hi)) n
  have hmulA := mul_le_mul_of_nonneg_right hccA hpowA
  have hpartA : min I1 (min I2 c2b) * γ i ^ n ≤ |α n i| :=
    le_trans hmulA (hAi.2 n hNAle)
  refine ⟨hpartA, fun j hj hij => ?_⟩
  have hmem : (i, j) ∈ Finset.Icc 1 d ×ˢ Finset.Icc 1 d :=
    Finset.mem_product.mpr ⟨hi, hj⟩
  have hNaP : (cfP (i, j)).2 ≤ S2 := by
    rw [hS2]
    exact Finset.le_sup (f := fun p => (cfP p).2) hmem
  have hNPle : (cfP (i, j)).2 ≤ n := le_trans hNaP (le_trans hS2N hn)
  have hccP : min I1 (min I2 c2b) ≤ (cfP (i, j)).1 :=
    le_trans hcI2 (Finset.inf'_le _ hmem)
  have hP0 := (hfP _ hmem).2 n hNPle
  dsimp only at hP0
  have hij' : i ≠ j := Ne.symm hij
  have hP := hP0 hij'
  constructor
  · intro heq
    have hGbound := hP.1 heq
    have hnnB : (0 : ℝ) ≤ ‖δ d‖ ^ n := pow_nonneg (norm_nonneg _) n
    have hmulG := mul_le_mul_of_nonneg_right hccP hnnB
    have hαG : min I1 (min I2 c2b) * ‖δ d‖ ^ n ≤ |α n i - G j n| :=
      le_trans hmulG hGbound
    have hmulB := mul_le_mul_of_nonneg_right hc2b_le hnnB
    have hN2ble : N2b ≤ n := le_trans hN2bN hn
    rcases order_of_pair_eq heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hαG ⊢
      exact ⟨le_trans hmulB (h2b n hN2ble), hαG⟩
    · rw [h1, h2] at hαG ⊢
      have hαα : min I1 (min I2 c2b) * ‖δ d‖ ^ n ≤ |α n d - α n (d - 1)| := by
        rw [abs_sub_comm]
        exact le_trans hmulB (h2b n hN2ble)
      exact ⟨hαα, hαG⟩
  · intro hne
    have hMb := hP.2 hne
    have hMnn : (0 : ℝ) ≤ max (γ i) (γ j) ^ n :=
      pow_nonneg (le_of_lt (lt_max_iff.mpr (Or.inl (hpos i hi)))) n
    have hmulM := mul_le_mul_of_nonneg_right hccP hMnn
    exact ⟨le_trans hmulM hMb.1, le_trans hmulM hMb.2⟩

end

end MetaMathlibExt
