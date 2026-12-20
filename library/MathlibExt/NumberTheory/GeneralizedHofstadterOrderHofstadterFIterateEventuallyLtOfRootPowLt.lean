/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrder
import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLIterateBasic
import MathlibExt.NumberTheory.GeneralizedHofstadterGaloisInsertion

/-!
# Eventual order of iterated Hofstadter functions

This module proves eventual strict order of Hofstadter iterates when the corresponding
powers of their positive real roots are strictly ordered. A conserved weighted sum and a
decreasing weighted square sum give convergence of normalized substitution increments.
Bounds between substitution endpoints then give the growth rates of `hofL` and `hofstadterF`.

Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Corollary 16 (`jis-2026-26.3.3-cor-16`).
-/

open Filter Topology

namespace MetaMathlibExt

@[expose] public section

/-- For a sequence $u : \mathbb{N} \to \mathbb{R}$ and natural numbers $d$ and $n$,
$\sum_{i < d} u_{n+1+i} = \sum_{i < d} u_{n+i} + u_{n+d} - u_n$: moving a window of $d$ consecutive
terms one step to the right adds $u_{n+d}$ and removes $u_n$. It follows from
`Finset.sum_range_succ` and `Finset.sum_range_succ'`.

Source: derived here. -/
lemma window_shift (u : ℕ → ℝ) (d n : ℕ) :
    (∑ i ∈ Finset.range d, u (n + 1 + i)) =
      (∑ i ∈ Finset.range d, u (n + i)) + u (n + d) - u n := by
  have h := Finset.sum_range_succ' (fun i => u (n + i)) d
  rw [Finset.sum_range_succ] at h
  simp only [Nat.add_zero] at h
  simp only [Nat.add_left_comm, Nat.add_comm] at h ⊢
  linarith

/-- Let $d \in \mathbb{N}$, let $0 < a < 1$ and let $u : \mathbb{N} \to \mathbb{R}$ be a sequence of
positive numbers with $u_{n+d+1} = a \, u_{n+d} + (1 - a) \, u_n$ for every $n \in \mathbb{N}$. Then
$u$ converges to a limit $c > 0$.

Source: derived here. -/
lemma convex_recurrence_tendsto (u : ℕ → ℝ) (d : ℕ) {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1)
    (hupos : ∀ n, 0 < u n)
    (hu : ∀ n, u (n + d + 1) = a * u (n + d) + (1 - a) * u n) :
    ∃ c, 0 < c ∧ Tendsto u atTop (𝓝 c) := by
  let V := fun n => u (n + d) + (1 - a) * ∑ i ∈ Finset.range d, u (n + i)
  let E := fun n => u (n + d) ^ 2 + (1 - a) * ∑ i ∈ Finset.range d, u (n + i) ^ 2
  have hV (n : ℕ) : V (n + 1) = V n := by
    dsimp [V]
    rw [window_shift]
    rw [show n + 1 + d = n + d + 1 by omega, hu]
    ring
  have hE (n : ℕ) : E (n + 1) = E n - a * (1 - a) * (u (n + d) - u n) ^ 2 := by
    dsimp [E]
    rw [window_shift (fun n => u n ^ 2)]
    rw [show n + 1 + d = n + d + 1 by omega, hu]
    ring
  have hEanti : Antitone E := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hE]
    have hp : 0 ≤ a * (1 - a) * (u (n + d) - u n) ^ 2 := by positivity
    linarith
  have hEbdd : BddBelow (Set.range E) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [E]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hEt := tendsto_atTop_ciInf hEanti hEbdd
  have hdiff : Tendsto (fun n => a * (1 - a) * (u (n + d) - u n) ^ 2)
      atTop (𝓝 0) := by
    have h := hEt.sub (hEt.comp (tendsto_add_atTop_nat 1))
    simp only [sub_self] at h
    convert h using 1
    ext n
    simp only [Function.comp_apply]
    rw [hE]
    ring
  have hsq : Tendsto (fun n => (u (n + d) - u n) ^ 2) atTop (𝓝 0) := by
    have h := hdiff.div_const (a * (1 - a))
    simp only [zero_div] at h
    convert h using 1
    ext n
    exact (mul_div_cancel_left₀ _ (by positivity : a * (1 - a) ≠ 0)).symm
  have hgap : Tendsto (fun n => u (n + d) - u n) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h
  have hstep : Tendsto (fun n => u (n + 1) - u n) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat d).mp
    have h := hgap.const_mul (-(1 - a))
    simp only [mul_zero] at h
    convert h using 1
    ext n
    rw [hu]
    ring
  have hshift (i : ℕ) : Tendsto (fun n => u (n + i) - u n) atTop (𝓝 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := (hstep.comp (tendsto_add_atTop_nat i)).add ih
      simp only [add_zero] at h
      convert h using 1
      ext n
      simp only [Function.comp_apply]
      rw [Nat.add_succ]
      ring
  have hVconst (n : ℕ) : V n = V 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hV, ih]
  have hvdiff : Tendsto (fun n => V 0 - (1 + (1 - a) * d) * u n) atTop (𝓝 0) := by
    have h := (hshift d).add ((tendsto_finsetSum (Finset.range d)
      (fun i _ => hshift i)).const_mul (1 - a))
    simp only [Finset.sum_const_zero, mul_zero, add_zero] at h
    convert h using 1
    ext n
    rw [← hVconst n]
    dsimp [V]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hVpos : 0 < V 0 := by
    dsimp [V]
    exact add_pos_of_pos_of_nonneg (hupos _)
      (mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => (hupos _).le))
  refine ⟨V 0 / (1 + (1 - a) * d), div_pos hVpos (by positivity), ?_⟩
  have hden : (1 + (1 - a) * (d : ℝ)) ≠ 0 := by positivity
  have h := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => V 0) atTop (𝓝 (V 0))).sub
    hvdiff).div_const (1 + (1 - a) * d)
  simp only [sub_zero] at h
  convert h using 1
  ext n
  field_simp [hden]
  ring

/-- Let $k \ge 1$ and let $L_k$ be the image length (`hofL`): $L_k(n)$ is the length of the image,
under the substitution $\tau_k$ that sends the letter $k$ to $k\,1$ and every other letter $i$ to
$i + 1$, of the first $n$ letters of the fixed point $x_k$ of $\tau_k$ starting with $k$. For all
$r, n \in \mathbb{N}$ the iterates of $L_k$ satisfy $L_k^{r+k}(n) = L_k^{r+k-1}(n) + L_k^r(n)$,
where $L_k^m$ is the $m$-fold iterate of $L_k$.

Source: derived here. -/
lemma length_iterate_rec {k : ℕ} (hk : 1 ≤ k) (r n : ℕ) :
    (hofL k)^[r + (k - 1) + 1] n =
      (hofL k)^[r + (k - 1)] n + (hofL k)^[r] n := by
  rw [Function.iterate_succ_apply', (hofL_eq_add_hofCount hk _).2]
  congr 1
  rw [Nat.add_comm r (k - 1), Function.iterate_add_apply]
  exact (hofstadterF_hofL_galoisInsertion hk (k - 1)).2 _

/-- Let $k \ge 1$, let $a > 0$ satisfy $a^k + a - 1 = 0$ and let $L_k$ be the image length (`hofL`):
$L_k(n)$ is the length of the image, under the substitution $\tau_k$ that sends the letter $k$ to
$k\,1$ and every other letter $i$ to $i + 1$, of the first $n$ letters of the fixed point $x_k$ of
$\tau_k$ starting with $k$. For every $n \in \mathbb{N}$, the ratio
$(L_k^{r+1}(n+1) - L_k^{r+1}(n)) / (L_k^{r}(n+1) - L_k^{r}(n))$, computed in $\mathbb{R}$ with
$x / 0 = 0$, tends to $a^{-1}$ as $r \to \infty$, where $L_k^m$ is the $m$-fold iterate of $L_k$.

Source: derived here. -/
lemma length_increment_ratio {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : 0 < a ∧ a ^ k + a - 1 = 0) (n : ℕ) :
    Tendsto (fun r =>
      (((hofL k)^[r + 1] (n + 1) : ℝ) - (hofL k)^[r + 1] n) /
        (((hofL k)^[r] (n + 1) : ℝ) - (hofL k)^[r] n)) atTop (𝓝 a⁻¹) := by
  have ha1 : a < 1 := by
    have hpow := pow_pos ha.1 k
    linarith [ha.2]
  let b := fun r => ((hofL k)^[r] (n + 1) : ℝ) - (hofL k)^[r] n
  have hb (r : ℕ) : 0 < b r := by
    dsimp only [b]
    exact sub_pos.mpr (by exact_mod_cast (hofL_iterate_basic hk r).2.2.2.2.2.1 (Nat.lt_succ_self n))
  have hrec (r : ℕ) : b (r + (k - 1) + 1) = b (r + (k - 1)) + b r := by
    dsimp only [b]
    rw [length_iterate_rec hk, length_iterate_rec hk]
    push_cast
    ring
  let u := fun r => a ^ r * b r
  have hurec (r : ℕ) : u (r + (k - 1) + 1) =
      a * u (r + (k - 1)) + (1 - a) * u r := by
    dsimp only [u]
    rw [hrec, pow_add, pow_add]
    have hp : a ^ (k - 1) * a = 1 - a := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
      linarith [ha.2]
    rw [pow_one]
    linear_combination a ^ r * b r * hp
  obtain ⟨c, hc, ht⟩ := convex_recurrence_tendsto u (k - 1) ha.1 ha1
    (fun r => mul_pos (pow_pos ha.1 r) (hb r)) hurec
  have h := ((ht.comp (tendsto_add_atTop_nat 1)).div ht hc.ne').div_const a
  simp only [div_self hc.ne', one_div] at h
  convert h using 1
  ext r
  change b (r + 1) / b r = (a ^ (r + 1) * b (r + 1) / (a ^ r * b r)) / a
  rw [pow_succ]
  field_simp [ha.1.ne', (hb r).ne']

open scoped Classical in
/-- Let $k \ge 1$, let $a > 0$ satisfy $a^k + a - 1 = 0$ and let $L_k$ be the image length (`hofL`):
$L_k(n)$ is the length of the image, under the substitution $\tau_k$ that sends the letter $k$ to
$k\,1$ and every other letter $i$ to $i + 1$, of the first $n$ letters of the fixed point $x_k$ of
$\tau_k$ starting with $k$. For every $\varepsilon > 0$ there is $r \in \mathbb{N}$ such that
$(a^{-1} - \varepsilon) L_k^r(n) \le L_k^{r+1}(n) \le (a^{-1} + \varepsilon) L_k^r(n)$ for every
$n \in \mathbb{N}$, where $L_k^m$ is the $m$-fold iterate of $L_k$.

Source: derived here. -/
lemma length_endpoint_bounds {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : 0 < a ∧ a ^ k + a - 1 = 0) {e : ℝ} (he : 0 < e) :
    ∃ r, ∀ n,
      (a⁻¹ - e) * (hofL k)^[r] n ≤ ((hofL k)^[r + 1] n : ℝ) ∧
      ((hofL k)^[r + 1] n : ℝ) ≤ (a⁻¹ + e) * (hofL k)^[r] n := by
  have hrepr : ∀ i : Fin (k + 1), ∃ m,
      (∃ n, hofWord k n = i) → hofWord k m = i := by
    intro i
    by_cases h : ∃ n, hofWord k n = i
    · obtain ⟨m, hm⟩ := h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose p hp using hrepr
  have hi (i : Fin (k + 1)) : ∀ᶠ r in atTop,
      a⁻¹ - e <
        (((hofL k)^[r + 1] (p i + 1) : ℝ) - (hofL k)^[r + 1] (p i)) /
          (((hofL k)^[r] (p i + 1) : ℝ) - (hofL k)^[r] (p i)) ∧
      (((hofL k)^[r + 1] (p i + 1) : ℝ) - (hofL k)^[r + 1] (p i)) /
        (((hofL k)^[r] (p i + 1) : ℝ) - (hofL k)^[r] (p i)) < a⁻¹ + e := by
    have ht := length_increment_ratio hk ha (p i)
    exact (ht.eventually_const_lt (by linarith)).and (ht.eventually_lt_const (by linarith))
  obtain ⟨r, hr⟩ := (eventually_all.mpr hi).exists
  have hstep (n : ℕ) :
      (a⁻¹ - e) * (((hofL k)^[r] (n + 1) : ℝ) - (hofL k)^[r] n) ≤
        ((hofL k)^[r + 1] (n + 1) : ℝ) - (hofL k)^[r + 1] n ∧
      ((hofL k)^[r + 1] (n + 1) : ℝ) - (hofL k)^[r + 1] n ≤
        (a⁻¹ + e) * (((hofL k)^[r] (n + 1) : ℝ) - (hofL k)^[r] n) := by
    let i : Fin (k + 1) :=
      ⟨hofWord k n, by have h := hofCount_one_succ_le.letter_bounds hk n; omega⟩
    have hw : hofWord k n = hofWord k (p i) := (hp i ⟨n, rfl⟩).symm
    have hsame (t : ℕ) :
        ((hofL k)^[t] (n + 1) : ℝ) - (hofL k)^[t] n =
          ((hofL k)^[t] (p i + 1) : ℝ) - (hofL k)^[t] (p i) := by
      rw [(hofL_iterate_basic hk t).2.2.1 n, (hofL_iterate_basic hk t).2.2.1 (p i)]
      push_cast
      rw [hw]
      ring
    rw [hsame r, hsame (r + 1)]
    have hpos : 0 < ((hofL k)^[r] (p i + 1) : ℝ) - (hofL k)^[r] (p i) := by
      exact sub_pos.mpr (by exact_mod_cast
        (hofL_iterate_basic hk r).2.2.2.2.2.1 (Nat.lt_succ_self (p i)))
    exact ⟨(lt_div_iff₀ hpos).mp (hr i).1 |>.le,
      (div_lt_iff₀ hpos).mp (hr i).2 |>.le⟩
  refine ⟨r, ?_⟩
  intro n
  induction n with
  | zero => simp only [(hofL_iterate_basic hk r).2.1,
      (hofL_iterate_basic hk (r + 1)).2.1, Nat.cast_zero, mul_zero, le_refl, and_self]
  | succ n ih =>
    obtain ⟨hlo, hhi⟩ := hstep n
    constructor <;> nlinarith [ih.1, ih.2]

/-- Let $k \ge 1$, let $L_k$ be the image length (`hofL`): $L_k(n)$ is the length of the image,
under the substitution $\tau_k$ that sends the letter $k$ to $k\,1$ and every other letter $i$ to
$i + 1$, of the first $n$ letters of the fixed point $x_k$ of $\tau_k$ starting with $k$, and let
$r \in \mathbb{N}$. There is $B \in \mathbb{N}$ with $L_k^r(n+1) \le L_k^r(n) + B$ for every
$n \in \mathbb{N}$, where $L_k^r$ is the $r$-fold iterate of $L_k$.

Source: derived here. -/
lemma length_increment_bound {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ∃ B, ∀ n, (hofL k)^[r] (n + 1) ≤ (hofL k)^[r] n + B := by
  let B := ∑ i ∈ Finset.range (k + 1), ((hofTauList k)^[r] [i]).length
  refine ⟨B, fun n => ?_⟩
  rw [(hofL_iterate_basic hk r).2.2.1 n]
  have hlen : ((hofTauList k)^[r] [hofWord k n]).length ≤ B := by
    exact Finset.single_le_sum (a := hofWord k n) (s := Finset.range (k + 1))
      (f := fun i => ((hofTauList k)^[r] [i]).length) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by have h := hofCount_one_succ_le.letter_bounds hk n; omega))
  exact Nat.add_le_add_left hlen _

/-- Let $k \ge 1$, let $a > 0$ satisfy $a^k + a - 1 = 0$ and let $L_k$ be the image length (`hofL`):
$L_k(n)$ is the length of the image, under the substitution $\tau_k$ that sends the letter $k$ to
$k\,1$ and every other letter $i$ to $i + 1$, of the first $n$ letters of the fixed point $x_k$ of
$\tau_k$ starting with $k$. Then $L_k(n) / n \to a^{-1}$ as $n \to \infty$.

Source: derived here. -/
lemma length_limit {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : 0 < a ∧ a ^ k + a - 1 = 0) :
    Tendsto (fun n => (hofL k n : ℝ) / n) atTop (𝓝 a⁻¹) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hai : 0 < a⁻¹ := inv_pos.mpr ha.1
  let e := min (ε / 2) (a⁻¹ / 2)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have heb : e < a⁻¹ := (min_le_right _ _).trans_lt (by linarith)
  have heε : e ≤ ε / 2 := min_le_left _ _
  obtain ⟨r, hr⟩ := length_endpoint_bounds hk ha he
  obtain ⟨B, hB⟩ := length_increment_bound hk r
  obtain ⟨N, hN⟩ := exists_nat_gt ((a⁻¹ + e) * B / (ε / 2))
  refine ⟨N + 1, fun m hm => ?_⟩
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have herr : (a⁻¹ + e) * B < (ε / 2) * m := by
    have hNm : (N : ℝ) ≤ m := by exact_mod_cast (show N ≤ m by omega)
    have h := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp (hN.trans_le hNm)
    nlinarith
  let n := (hofstadterF k)^[r] m
  have hgc := (hofstadterF_hofL_galoisInsertion hk r).1
  have hupper : m ≤ (hofL k)^[r] n := (hgc m n).mp le_rfl
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    rw [hn0, (hofL_iterate_basic hk r).2.1] at hupper
    omega
  have hlower : (hofL k)^[r] (n - 1) < m := by
    by_contra h
    have hle := (hgc m (n - 1)).mpr (by omega)
    change n ≤ n - 1 at hle
    omega
  have hwidth : (hofL k)^[r] n ≤ (hofL k)^[r] (n - 1) + B := by
    simpa only [Nat.sub_add_cancel hn] using hB (n - 1)
  have hmono : Monotone (hofL k) := by
    simpa only [Function.iterate_one] using
      (hofL_iterate_basic hk 1).2.2.2.2.2.1.monotone
  have huL : hofL k m ≤ (hofL k)^[r + 1] n := by
    simpa only [Function.iterate_succ_apply'] using hmono hupper
  have hlL : (hofL k)^[r + 1] (n - 1) ≤ hofL k m := by
    simpa only [Function.iterate_succ_apply'] using hmono hlower.le
  have hu : (hofL k m : ℝ) ≤ (a⁻¹ + e) * ((m : ℝ) + B) := by
    have hm' : ((hofL k)^[r] n : ℝ) ≤ (m : ℝ) + B := by exact_mod_cast (show
      (hofL k)^[r] n ≤ m + B by omega)
    have huL' : (hofL k m : ℝ) ≤ (hofL k)^[r + 1] n := by exact_mod_cast huL
    have hbpos : 0 < a⁻¹ + e := by positivity
    nlinarith [(hr n).2]
  have hl : (a⁻¹ - e) * ((m : ℝ) - B) ≤ (hofL k m : ℝ) := by
    have hm' : (m : ℝ) - B ≤ ((hofL k)^[r] (n - 1) : ℝ) := by
      have h : m ≤ (hofL k)^[r] (n - 1) + B := by omega
      have h' : (m : ℝ) ≤ ((hofL k)^[r] (n - 1) : ℝ) + B := by exact_mod_cast h
      linarith
    have hlL' : ((hofL k)^[r + 1] (n - 1) : ℝ) ≤ hofL k m := by exact_mod_cast hlL
    nlinarith [(hr (n - 1)).1]
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hmpos]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hmpos]
    nlinarith

/-- Let $k \ge 1$, let $a > 0$ satisfy $a^k + a - 1 = 0$ and let $F_k$ be the generalized Hofstadter
function (`hofstadterF`), given by $F_k(0) = 0$ and $F_k(n) = n - F_k^k(n - 1)$ for $n \ge 1$, where
$F_k^k$ is the $k$-fold iterate of $F_k$. Then $F_k(n) / n \to a$ as $n \to \infty$.

Source: derived here. -/
lemma function_limit {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : 0 < a ∧ a ^ k + a - 1 = 0) :
    Tendsto (fun n => (hofstadterF k n : ℝ) / n) atTop (𝓝 a) := by
  have hb := hofstadterF_iterate_basic (j := 1) le_rfl hk
  simp only [Function.iterate_one] at hb
  obtain ⟨_, _, hpos, _, _, _, hmono, hsurj, _⟩ := hb
  have htop : Tendsto (hofstadterF k) atTop atTop :=
    hmono.tendsto_atTop_atTop fun b => by obtain ⟨n, hn⟩ := hsurj b; exact ⟨n, hn.ge⟩
  have hstep (n : ℕ) : hofL k (n + 1) ≤ hofL k n + 2 := by
    have h := (hofL_iterate_basic hk 1).2.2.1 n
    simp only [Function.iterate_one] at h
    rw [h]
    apply Nat.add_le_add_left
    simp only [hofTauList, hofTau, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split_ifs <;> simp
  have hnear : ∀ᶠ m in atTop, m ≤ hofL k (hofstadterF k m) ∧
      hofL k (hofstadterF k m) ≤ m + 2 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hgc := (hofstadterF_hofL_galoisInsertion hk 1).1
    simp only [Function.iterate_one] at hgc
    have hu := (hgc m (hofstadterF k m)).mp le_rfl
    have hn := hpos m hm
    have hl : hofL k (hofstadterF k m - 1) < m := by
      by_contra h
      have h' := (hgc m (hofstadterF k m - 1)).mpr (by omega)
      omega
    have h' := hstep (hofstadterF k m - 1)
    rw [Nat.sub_add_cancel hn] at h'
    exact ⟨hu, by omega⟩
  have hzero : Tendsto (fun m => (hofL k (hofstadterF k m) : ℝ) / m - 1)
      atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun m : ℕ => (2 : ℝ) / m)
    · filter_upwards [hnear, eventually_ge_atTop 1] with m hm hmp
      have hp : 0 < (m : ℝ) := by exact_mod_cast hmp
      have hu : (m : ℝ) ≤ hofL k (hofstadterF k m) := by exact_mod_cast hm.1
      rw [sub_nonneg, le_div_iff₀ hp]
      simpa only [one_mul] using hu
    · filter_upwards [hnear, eventually_ge_atTop 1] with m hm hmp
      have hp : 0 < (m : ℝ) := by exact_mod_cast hmp
      have hu : (hofL k (hofstadterF k m) : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hm.2
      rw [sub_le_iff_le_add, div_le_iff₀ hp]
      rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul]
      linarith
    · exact tendsto_const_div_atTop_nhds_zero_nat 2
  have hunit : Tendsto (fun m => (hofL k (hofstadterF k m) : ℝ) / m) atTop (𝓝 1) := by
    have h := hzero.add_const 1
    simpa only [zero_add, sub_add_cancel] using h
  have h := hunit.div ((length_limit hk ha).comp htop) (inv_ne_zero ha.1.ne')
  simp only [one_div, inv_inv] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hp : (hofstadterF k m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans_le (hpos m hm)).ne'
  have hl : (hofL k (hofstadterF k m) : ℝ) ≠ 0 := by
    have hl := (hofL_iterate_basic hk 1).2.2.2.2.2.2.1 (hofstadterF k m)
    simp only [Function.iterate_one] at hl
    have hpositive : 0 < hofL k (hofstadterF k m) :=
      (Nat.zero_lt_one.trans_le (hpos m hm)).trans_le hl.1
    exact_mod_cast hpositive.ne'
  change (hofL k (hofstadterF k m) : ℝ) / m /
    ((hofL k (hofstadterF k m) : ℝ) / hofstadterF k m) = (hofstadterF k m : ℝ) / m
  field_simp [hl, hp]

/-- Let $k \ge 1$, let $a > 0$ satisfy $a^k + a - 1 = 0$ and let $F_k$ be the generalized Hofstadter
function (`hofstadterF`), given by $F_k(0) = 0$ and $F_k(n) = n - F_k^k(n - 1)$ for $n \ge 1$, where
$F_k^k$ is the $k$-fold iterate of $F_k$. For every $j \in \mathbb{N}$, $F_k^j(n) / n \to a^j$ as
$n \to \infty$, where $F_k^j$ is the $j$-fold iterate of $F_k$ (the identity for $j = 0$).

Source: derived here. -/
lemma iterate_limit {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : 0 < a ∧ a ^ k + a - 1 = 0) (j : ℕ) :
    Tendsto (fun n => ((hofstadterF k)^[j] n : ℝ) / n) atTop (𝓝 (a ^ j)) := by
  have hb := hofstadterF_iterate_basic (j := 1) le_rfl hk
  simp only [Function.iterate_one] at hb
  have ht : Tendsto (hofstadterF k) atTop atTop :=
    hb.2.2.2.2.2.2.1.tendsto_atTop_atTop fun b => by
      obtain ⟨n, hn⟩ := hb.2.2.2.2.2.2.2.1 b
      exact ⟨n, hn.ge⟩
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_self (by exact_mod_cast (Nat.zero_lt_one.trans_le hn).ne' : (n : ℝ) ≠ 0)).symm
  | succ j ih =>
    have h := (ih.comp ht).mul (function_limit hk ha)
    rw [pow_succ]
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (hofstadterF k n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_one.trans_le (hb.2.2.1 n hn)).ne'
    simp only [Function.comp_apply, Function.iterate_succ_apply]
    field_simp [hp]

/-- **Eventual order of iterated Hofstadter functions from their growth rates.** Let $k, k' \ge 1$
and $j, j' \ge 0$, let $F_k$ be the generalized Hofstadter function, write $F_k^i$ for its
$i$-fold iterate, let $\alpha > 0$ be a root of $X^k + X - 1$, and let $\alpha' > 0$ be a root of
$X^{k'} + X - 1$. If $\alpha^j < \alpha'^{j'}$, then $F_k^j(n) < F_{k'}^{j'}(n)$ for all
sufficiently large $n$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Corollary 16 (`jis-2026-26.3.3-cor-16`). -/
public theorem hofstadterF_iterate_eventually_lt_of_root_pow_lt {k k' : ℕ} (hk : 1 ≤ k)
    (hk' : 1 ≤ k') (j j' : ℕ) {α α' : ℝ} (hα : 0 < α ∧ α ^ k + α - 1 = 0)
    (hα' : 0 < α' ∧ α' ^ k' + α' - 1 = 0) (hlt : α ^ j < α' ^ j') :
    ∀ᶠ n in atTop, (hofstadterF k)^[j] n < (hofstadterF k')^[j'] n := by
  have h := (iterate_limit hk hα j).eventually_lt (iterate_limit hk' hα' j') hlt
  filter_upwards [h, eventually_ge_atTop 1] with n hn hnp
  have hp : 0 < (n : ℝ) := by exact_mod_cast hnp
  exact_mod_cast (div_lt_div_iff_of_pos_right hp).mp hn

end

end MetaMathlibExt
