/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.Combinatorics.Shamir.Matchings
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Complete matchings and the deletion-drift benchmark -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Perfect matchings of the complete triple system -/

section
open Finset

private lemma surviving_complete {α : Type*} [DecidableEq α] (V Z : Finset α) :
    survivingEdges (V.powersetCard 3) Z = (V \ Z).powersetCard 3 := by
  ext e
  simp only [survivingEdges, mem_filter, mem_powersetCard, subset_sdiff]
  tauto

/-- **Complete triple-matching count.** On a finite ground set with $3n$ vertices, the number
$\Phi$ of perfect matchings using arbitrary triples satisfies $\Phi\,n!\,6^n=(3n)!$.
This includes $n=0$, when the empty matching is the unique perfect matching.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (8))][kahn2023shamir]. -/
lemma complete_matching_factorial {α : Type*} [DecidableEq α] (n : ℕ) (V : Finset α)
    (hV : V.card = 3 * n) :
    (matchings V (V.powersetCard 3)).card * n.factorial * 6 ^ n = (3 * n).factorial := by
  classical
  induction n generalizing V with
  | zero =>
    have he : V = ∅ := card_eq_zero.mp (by simpa using hV)
    subst V
    have hk : (∅ : Finset α).powersetCard 3 = ∅ := card_eq_zero.mp (by simp)
    have hm : matchings (∅ : Finset α) ∅ = {∅} := by
      ext M
      rw [mem_matchings, mem_singleton]
      refine ⟨fun h => Subset.antisymm h.1 (empty_subset _), ?_⟩
      rintro rfl
      exact ⟨Subset.rfl, fun a ha => (notMem_empty a ha).elim, by simp⟩
    simp [hk, hm]
  | succ n ih =>
    let K := V.powersetCard 3
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < V.card)
    let S := K.filter (x ∈ ·)
    have hs : S.card = (3 * n + 2).choose 2 := by
      have h := card_filter_powersetCard_subset ({x} : Finset α) V 3
        (singleton_subset_iff.mpr hx) (by simp)
      simpa only [singleton_subset_iff, card_singleton, hV,
        show 3 * (n + 1) - 1 = 3 * n + 2 by omega] using h
    have hw (e : Finset α) (he : e ∈ S) :
        matchWeight V K e * (n.factorial * 6 ^ n) = (3 * n).factorial := by
      obtain ⟨heV, he₃⟩ := mem_powersetCard.mp (mem_filter.mp he).1
      have hcard : (V \ e).card = 3 * n := by rw [card_sdiff_of_subset heV, hV, he₃]; omega
      simpa only [matchWeight, K, surviving_complete, mul_assoc] using ih (V \ e) hcard
    have hcount : (matchings V K).card * (n.factorial * 6 ^ n) =
        (3 * n + 2).choose 2 * (3 * n).factorial := by
      rw [cover_once V K (fun e he => (mem_powersetCard.mp he).1) x hx, sum_mul]
      change (∑ e ∈ S, _) = _
      simp only [sum_congr rfl hw, sum_const, nsmul_eq_mul, Nat.cast_id, hs]
    have hpair : (3 * n + 2).choose 2 * 2 = (3 * n + 2) * (3 * n + 1) := by
      simpa only [Nat.choose_one_right, show 3 * n + 2 - 1 = 3 * n + 1 by omega] using
        Nat.choose_succ_right_eq (3 * n + 2) 1
    calc
      _ = ((matchings V K).card * (n.factorial * 6 ^ n)) * ((n + 1) * 6) := by
        rw [Nat.factorial_succ, pow_succ]; ring
      _ = ((3 * n + 2).choose 2 * 2) * (3 * n + 3) * (3 * n).factorial := by rw [hcount]; ring
      _ = (3 * (n + 1)).factorial := by
        rw [hpair, show 3 * (n + 1) = 3 * n + 2 + 1 by omega, Nat.factorial_succ (3 * n + 2),
          Nat.factorial_succ (3 * n + 1), Nat.factorial_succ (3 * n)]
        ring

end

/-! ## The complete matching count on the logarithmic scale -/

section
open Finset Real

private lemma log_factorial_diff {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Ico a b, log ((k + 1 : ℕ) : ℝ) = log b.factorial - log a.factorial := by
  rw [← sum_Ico_sub (fun j : ℕ => log j.factorial) hab]
  apply sum_congr rfl
  intro k _
  rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  ring

private lemma log_factorial_integral {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    let I := b * log b - a * log a - b + a
    I ≤ log b.factorial - log a.factorial ∧
      log b.factorial - log a.factorial ≤ I + (log b - log a) := by
  have ha₀ : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hmono : MonotoneOn log (Set.Icc (a : ℝ) b) := fun _ hx _ _ hxy =>
    log_le_log (ha₀.trans_le hx.1) hxy
  have hr := hmono.integral_le_sum_Ico hab
  have hl := hmono.sum_le_integral_Ico hab
  have he := sum_Ico_sub (fun j : ℕ => log j) hab
  rw [sum_sub_distrib, log_factorial_diff hab] at he
  rw [integral_log, log_factorial_diff hab] at hr
  rw [integral_log] at hl
  exact ⟨hr, by linarith only [hl, he]⟩

private lemma degree_formula {n : ℕ} (hn : 0 < n) :
    ((3 * n).choose 3 : ℝ) / n = ((3 * n : ℝ) - 1) * (3 * n - 2) / 2 := by
  have h : (3 * n).choose 3 = n * (3 * n - 1).choose 2 := by
    simpa only [Nat.mul_comm n 3] using Nat.choose_mul_right (m := n) (n := 3) (by decide)
  rw [h, Nat.cast_mul, Nat.cast_choose_two, Nat.cast_sub (by omega : 1 ≤ 3 * n)]
  push_cast
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  field_simp
  ring

/- **Log count of complete triple matchings.** On $3n$ vertices with $n>0$, let $\Phi$ be the
number of partitions into triples and $D=\binom{3n}{3}/n$. The difference between $\log\Phi$ and
$n\log D-2n$ lies in $[0,\log 3+5]$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (8))][kahn2023shamir];
the finite one-sided estimates are obtained by sum–integral comparison. -/
private lemma complete_log_bounds {α : Type*} [DecidableEq α] (V : Finset α) {n : ℕ} (hn : 0 < n)
    (hV : V.card = 3 * n) :
    let Φ := (matchings V (V.powersetCard 3)).card
    let D := ((3 * n).choose 3 : ℝ) / n
    0 ≤ log Φ - (n * log D - 2 * n) ∧ log Φ - (n * log D - 2 * n) ≤ log 3 + 5 := by
  let Φ := (matchings V (V.powersetCard 3)).card
  let D := ((3 * n).choose 3 : ℝ) / n
  let B := (3 * (n : ℝ)) ^ 2 / 2
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : D = ((3 * n : ℝ) - 1) * (3 * n - 2) / 2 := degree_formula hn
  have hdn : (n : ℝ) ^ 2 ≤ D := by
    rw [hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn₁) (show (0 : ℝ) ≤ 7 * n - 2 by linarith)]
  have hD := (sq_pos_of_pos hn₀).trans_le hdn
  have hB : 0 < B := by dsimp [B]; positivity
  have hdB : D ≤ B := by dsimp [B]; rw [hd]; linarith
  have hlogs : n * (log B - log D) ≤ 5 := by
    have h := log_le_sub_one_of_pos (div_pos hB hD)
    rw [log_div hB.ne' hD.ne'] at h
    apply (mul_le_mul_of_nonneg_left h hn₀.le).trans
    have he : n * (B / D - 1) = n * (B - D) / D := by field_simp
    rw [he, div_le_iff₀ hD, hd]
    dsimp [B]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn₁) (show (0 : ℝ) ≤ 27 * n - 5 by linarith)]
  have hc : Φ * n.factorial * 6 ^ n = (3 * n).factorial := complete_matching_factorial n V hV
  have hΦ : Φ ≠ 0 := fun h => (Nat.factorial_ne_zero (3 * n)) (by simpa [h] using hc.symm)
  have hlog := congrArg (fun k : ℕ => log (k : ℝ)) hc
  have hf₀ : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hp₀ : (Φ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΦ
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hlog
  rw [log_mul (mul_ne_zero hp₀ hf₀) (pow_ne_zero n (by norm_num : (6 : ℝ) ≠ 0)),
    log_mul hp₀ hf₀, log_pow] at hlog
  obtain ⟨hlo, hup⟩ := log_factorial_integral hn (by omega : n ≤ 3 * n)
  simp only [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num : (3 : ℝ) ≠ 0) hn₀.ne'] at hlo hup
  have hlogB : log B = 2 * (log 3 + log n) - log 2 := by
    dsimp only [B]
    rw [log_div (pow_ne_zero 2 (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hn₀.ne'))
      (by norm_num : (2 : ℝ) ≠ 0), log_pow, log_mul (by norm_num : (3 : ℝ) ≠ 0) hn₀.ne',
      Nat.cast_ofNat]
  have h₆ : log 6 = log 3 + log 2 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  change 0 ≤ log Φ - (n * log D - 2 * n) ∧ _
  rw [h₆] at hlog
  have hscale : n * log B - 2 * n ≤ log Φ ∧ log Φ ≤ n * log B - 2 * n + log 3 := by
    rw [hlogB]
    constructor <;> linarith only [hlo, hup, hlog]
  exact ⟨by linarith only [hscale.1, mul_le_mul_of_nonneg_left (log_le_log hD hdB) hn₀.le],
    by linarith only [hscale.2, hlogs]⟩

end

/-! ## The predictable drift in the edge-deletion process -/

section
open Finset Real

/-- **Predictable drift after deleting edges.** For natural numbers $n,K,t$, this is the sum of
$n/(K-i)$ over $0\le i<t$, where $K-i$ is truncated at zero and division by zero is defined to
be zero. In the feasible range $t\le K$, the denominators are the successive edge counts before
each deletion from a system with $K$ edges and $n$ edges per perfect matching.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (9)–(11))][kahn2023shamir]. -/
@[expose] noncomputable def deletionDrift (n K t : ℕ) : ℝ := ∑ i ∈ range t, (n : ℝ) / (K - i : ℕ)

private lemma log_increment {s : ℝ} (hs : 0 < s) :
    1 / (s + 1) ≤ log (s + 1) - log s ∧ log (s + 1) - log s ≤ 1 / s := by
  have ht : 0 < s + 1 := by linarith
  rw [← log_div ht.ne' hs.ne']
  constructor
  · apply le_trans _ (one_sub_inv_le_log_of_pos (div_pos ht hs))
    rw [inv_div]
    apply le_of_eq
    field_simp
    ring
  · apply (log_le_sub_one_of_pos (div_pos ht hs)).trans_eq
    field_simp
    ring

/- **Harmonic drift error.** After $t<K$ deletions from $K$ edges, put $m=K-t$. For each natural
$n$, the difference between $n\log(K/m)$ and the sum of the predictable losses $n/(K-i)$ for
$0\le i<t$ is nonnegative and at most $n/m-n/K$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (11))][kahn2023shamir]. -/
private lemma deletion_drift_error (n K t : ℕ) (ht : t < K) :
    let m := K - t
    0 ≤ n * log (K / (m : ℝ)) - deletionDrift n K t ∧
      n * log (K / (m : ℝ)) - deletionDrift n K t ≤ (n : ℝ) / m - n / K := by
  have hK : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have aux (i : ℕ) (hi : i < K) :
      0 ≤ n * (log K - log (K - i : ℕ)) - deletionDrift n K i ∧
      n * (log K - log (K - i : ℕ)) - deletionDrift n K i ≤ (n : ℝ) / (K - i : ℕ) - n / K := by
    induction i with
    | zero => simp [deletionDrift]
    | succ i ih =>
      have hi' : i < K := by omega
      obtain ⟨hlo, hup⟩ := ih hi'
      let s := K - (i + 1)
      have hs : 0 < (s : ℝ) := by exact_mod_cast (by dsimp [s]; omega : 0 < s)
      have he : K - i = s + 1 := by dsimp [s]; omega
      have hsum : deletionDrift n K (i + 1) = deletionDrift n K i + (n : ℝ) / (K - i : ℕ) := by
        simp only [deletionDrift, sum_range_succ]
      rw [hsum, he, Nat.cast_add_one]
      rw [he, Nat.cast_add_one] at hlo hup
      obtain ⟨h₁, h₂⟩ := log_increment hs
      change 0 ≤ n * (log K - log s) - _ ∧ n * (log K - log s) - _ ≤ (n : ℝ) / s - n / K
      have h₁' := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n)
      have h₂' := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) n)
      simp only [mul_one_div] at h₁' h₂'
      constructor <;> linarith only [hlo, hup, h₁', h₂']
  have hm : (0 : ℝ) < (K - t : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  simpa only [log_div hK.ne' hm.ne'] using aux t ht

end

/-! ## The matching-count benchmark for the deletion process -/

section
open Finset Real

/- **Finite deletion benchmark.** From the $K=\binom{3n}{3}$ triples on a finite ground set of
$3n$ vertices, with $n>0$, consider deleting $K-m$ edges for $0<m\leq K$. Write $\Phi_0$ for
the number of complete triple matchings and $S$ for the sum of $n/j$ over $m<j\leq K$. Then
$0\leq (\log\Phi_0-S)-(n\log(m/n)-2n)\leq\log 3+5+n/m-n/K$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (8), (11),
(13))][kahn2023shamir];
the finite remainder bounds are derived here. -/
private lemma deletion_benchmark_bounds {α : Type*} [DecidableEq α] {n : ℕ} (hn : 0 < n)
    (V : Finset α)
    (hV : V.card = 3 * n) {m : ℕ} (hm : 0 < m) (hmK : m ≤ (3 * n).choose 3) :
    let K := (3 * n).choose 3
    let Φ := (matchings V (V.powersetCard 3)).card
    let err := log Φ - deletionDrift n K (K - m) - (n * log (m / (n : ℝ)) - 2 * n)
    0 ≤ err ∧ err ≤ log 3 + 5 + (n : ℝ) / m - n / K := by
  let K := (3 * n).choose 3
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hK₀ : 0 < (K : ℝ) := Nat.cast_pos.mpr (hm.trans_le hmK)
  have hrem : K - (K - m) = m := Nat.sub_sub_self hmK
  obtain ⟨hlo, hup⟩ := deletion_drift_error n K (K - m) (by omega)
  rw [hrem, log_div hK₀.ne' hm₀.ne'] at hlo hup
  obtain ⟨hc, hc'⟩ := complete_log_bounds V hn hV
  change 0 ≤ _ - ((n : ℝ) * log (K / (n : ℝ)) - 2 * n) at hc
  change _ - ((n : ℝ) * log (K / (n : ℝ)) - 2 * n) ≤ _ at hc'
  rw [log_div hK₀.ne' hn₀.ne'] at hc hc'
  dsimp only
  rw [log_div hm₀.ne' hn₀.ne']
  change 0 ≤ log _ - deletionDrift n K (K - m) - _ ∧ _ ≤ log 3 + 5 + (n : ℝ) / m - n / K
  constructor <;> linarith only [hc, hc', hlo, hup]

/-- **From deletion drift to the entropy benchmark.** For a nonempty triple system $H$ on $3n$
vertices with $n>0$, suppose its log matching count is at least that of the complete system
minus the cumulative predictable drift and a real loss $a$. Then its log matching count is at
least $n\log(|H|/n)-2n-a$, with the convention $\log 0=0$.

Source: [J. Kahn, *Asymptotics for Shamir's problem*
(Sections 5 and 8, (53), (76))][kahn2023shamir]. -/
lemma entropy_benchmark_of_deletion {α : Type*} [DecidableEq α] {n : ℕ} (hn : 0 < n)
    (V : Finset α) (hV : V.card = 3 * n) (H : Finset (Finset α)) (hH : H ⊆ V.powersetCard 3)
    (hh : H.Nonempty) (loss : ℝ)
    (hA : log (matchings V (V.powersetCard 3)).card -
      deletionDrift n ((3 * n).choose 3) ((3 * n).choose 3 - H.card) - loss ≤
      log (matchings V H).card) :
    n * log (H.card / (n : ℝ)) - 2 * n - loss ≤ log (matchings V H).card := by
  have hmK := card_le_card hH
  rw [card_powersetCard, hV] at hmK
  have h := (deletion_benchmark_bounds hn V hV (card_pos.mpr hh) hmK).1
  linarith only [h, hA]

end

end MathlibExt.Combinatorics.Shamir
