/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.Shamir.Benchmark
public import MathlibExt.Combinatorics.Shamir.DeletionPaths
public import MathlibExt.Combinatorics.Shamir.Matchings
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Concentration of stopped matching losses -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Exponential moments under a finite law -/

section
open Finset

private lemma exp_quadratic {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.norm_exp_sub_one_sub_id_le (by simpa [Real.norm_eq_abs] using hx : ‖x‖ ≤ 1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  linarith [(abs_le.mp h).2]

-- Both signs of the parameter are included; a centered variable has variance at most ab.
private lemma bounded_centered_exp {α : Type*} (S : Finset α) (p w : α → ℝ)
    (hp : ∀ x ∈ S, 0 ≤ p x) (h₁ : ∑ x ∈ S, p x = 1) {a b θ : ℝ}
    (hw : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ b) (hb : 0 ≤ b)
    (hm : ∑ x ∈ S, p x * w x ≤ a) (hθ : |θ| * b ≤ 1) :
    let m := ∑ x ∈ S, p x * w x
    ∑ x ∈ S, p x * Real.exp (θ * (w x - m)) ≤ Real.exp (θ ^ 2 * a * b) := by
  let m := ∑ x ∈ S, p x * w x
  change ∑ x ∈ S, p x * Real.exp (θ * (w x - m)) ≤ _
  have hm₀ : 0 ≤ m := sum_nonneg fun x hx => mul_nonneg (hp x hx) (hw x hx).1
  have hmb : m ≤ b := calc
    _ ≤ ∑ x ∈ S, p x * b := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hw x hx).2 (hp x hx)
    _ = _ := by rw [← sum_mul, h₁, one_mul]
  have hmoment : ∑ x ∈ S, p x * (w x) ^ 2 ≤ m * b := by
    rw [sum_mul]
    exact sum_le_sum fun x hx => by
      have h := mul_le_mul_of_nonneg_left (hw x hx).2 (mul_nonneg (hp x hx) (hw x hx).1)
      linarith only [h]
  calc
    _ ≤ ∑ x ∈ S, p x * (1 + θ * (w x - m) + (θ * (w x - m)) ^ 2) := by
      apply sum_le_sum
      intro x hx
      apply mul_le_mul_of_nonneg_left _ (hp x hx)
      apply exp_quadratic
      rw [abs_mul]
      apply le_trans _ hθ
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg θ)
      rw [abs_le]
      constructor <;> linarith [(hw x hx).1, (hw x hx).2]
    _ = 1 + θ ^ 2 * ((∑ x ∈ S, p x * (w x) ^ 2) - m ^ 2) := by
      have he (x : α) : p x * (1 + θ * (w x - m) + (θ * (w x - m)) ^ 2) =
          p x * (1 - θ * m + θ ^ 2 * m ^ 2) + (p x * w x) * (θ - 2 * θ ^ 2 * m) +
            (p x * (w x) ^ 2) * θ ^ 2 := by ring
      simp only [he, sum_add_distrib, ← sum_mul, h₁]
      change 1 * _ + m * _ + _ = _
      ring
    _ ≤ 1 + θ ^ 2 * (a * b) := by
      have hab := mul_le_mul_of_nonneg_right hm hb
      gcongr
      linarith [sq_nonneg m]
    _ ≤ _ := by simpa [mul_assoc, add_comm] using Real.add_one_le_exp (θ ^ 2 * (a * b))

end

/-! ## The stopped matching-count martingale on actual deletion paths -/

section
open Finset Real

/-- **Fraction of matchings lost to one edge.** For a ground set $V$, edge family $H$ and
candidate $e$, divide the matching weight of $e$ by the total matching count on $V$. Division by
zero gives zero. For a nonempty present edge contained in $V$, the numerator counts matchings
containing it.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (9)–(10))][kahn2023shamir]. -/
@[expose]
noncomputable def matchLoss {α : Type*} [DecidableEq α] (V : Finset α) (H : Finset (Finset α))
    (e : Finset α) : ℝ := matchWeight V H e / ((matchings V H).card : ℝ)

/-- **Uniform bound on one-step matching losses.** This property requires at least one perfect
matching and, for every present edge, a loss fraction at most $Cn/|H|$, where $C$ is real and $n$
is a natural parameter. Division by zero is zero; for an empty family the edge inequalities are
vacuous.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (15)–(17))][kahn2023shamir]. -/
@[expose] def boundedLoss {α : Type*} [DecidableEq α] (V : Finset α) (n : ℕ) (C : ℝ)
    (H : Finset (Finset α)) : Prop := (matchings V H).Nonempty ∧
  ∀ e ∈ H, matchLoss V H e ≤ C * (n / (H.card : ℝ))

open Classical in
/-- **Stopped centered sum of matching losses.** Start at $H$. Before each deletion, stop
permanently if there is no matching or if a present edge has loss fraction greater than $Cn/|H|$.
Otherwise add the loss fraction for that deletion minus $n/|H|$, erase that edge and continue. An
empty list gives zero. All edge counts in the recursion refer to the current family, and division
by zero gives zero.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (15)–(18))][kahn2023shamir]. -/
@[expose] noncomputable def stoppedLoss {α : Type*} [DecidableEq α] (V : Finset α) (n : ℕ) (C : ℝ)
    (H : Finset (Finset α)) : List (Finset α) → ℝ
  | [] => 0
  | e :: es => if boundedLoss V n C H then
      (matchLoss V H e - n / (H.card : ℝ)) + stoppedLoss V n C (H.erase e) es else 0

private lemma exp_one_deletion {α : Type*} [DecidableEq α] (V : Finset α) (H : Finset (Finset α))
    {n : ℕ} (hV : V.card = 3 * n) (hH : H ⊆ V.powersetCard 3) {C θ : ℝ}
    (hgood : boundedLoss V n C H) (hm : 0 < H.card) (hθ : |θ| * (C * (n / (H.card : ℝ))) ≤ 1) :
    (∑ e ∈ H, exp (θ * (matchLoss V H e - n / (H.card : ℝ)))) ≤
      H.card * exp (θ ^ 2 * (n / (H.card : ℝ)) * (C * (n / (H.card : ℝ)))) := by
  let Φ : ℝ := (matchings V H).card
  let m : ℝ := H.card
  let g := n / m
  have hΦ : 0 < Φ := Nat.cast_pos.mpr (card_pos.mpr hgood.1)
  have hm' : 0 < m := Nat.cast_pos.mpr hm
  have hw := sum_matchWeight V H hV fun e he => (mem_powersetCard.mp (hH he)).symm
  have hw' : ∑ e ∈ H, (matchWeight V H e : ℝ) = Φ * n := by dsimp [Φ]; exact_mod_cast hw
  have hsum : ∑ _e ∈ H, m⁻¹ = 1 := by rw [sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ hm'.ne'
  have hmean : ∑ e ∈ H, m⁻¹ * matchLoss V H e = g := by
    rw [← mul_sum]
    simp only [matchLoss, ← sum_div, hw']
    change m⁻¹ * (Φ * n / Φ) = n / m
    field_simp
  have h := bounded_centered_exp H (fun _ => m⁻¹) (matchLoss V H) (fun _ _ => (inv_pos.mpr hm').le)
    hsum (fun e he => ⟨div_nonneg (Nat.cast_nonneg _) hΦ.le, hgood.2 e he⟩)
    (le_trans (div_nonneg (Nat.cast_nonneg _) hΦ.le) (hgood.2 _ (card_pos.mp hm).choose_spec))
    hmean.le (by exact hθ)
  dsimp only at h
  rw [hmean, ← mul_sum, inv_mul_eq_div] at h
  have hb := (div_le_iff₀ hm').mp h
  rw [mul_comm _ m] at hb
  exact hb

-- The square-drift budget telescopes, uniformly for all graphs with the same edge count. This
-- bound includes paths on which the process stops, not just paths that meet the weight bound.
private lemma stopped_loss_mgf {α : Type*} [DecidableEq α] (V : Finset α) {n : ℕ}
    (hV : V.card = 3 * n)
    (H : Finset (Finset α)) (hH : H ⊆ V.powersetCard 3) (t : ℕ) {m : ℕ} (hm : 0 < m)
    (hsize : H.card = m + t) {C θ : ℝ} (hC : 0 ≤ C) (hθ : |θ| * (C * (n / (m : ℝ))) ≤ 1) :
    (∑ L ∈ deletionPaths H t, exp (θ * stoppedLoss V n C H L)) ≤
      (deletionPaths H t).card * exp (θ ^ 2 * C * n ^ 2 * ((m : ℝ)⁻¹ - (H.card : ℝ)⁻¹)) := by
  classical
  let A := θ ^ 2 * C * n ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  induction t generalizing H with
  | zero => simp [deletionPaths, stoppedLoss, hsize]
  | succ t ih =>
    let s : ℝ := m + t
    let u : ℝ := H.card
    have hu : u = s + 1 := by dsimp [u, s]; rw [hsize]; push_cast; ring
    have hs : 0 < s := by dsimp [s]; positivity
    have hu₀ : 0 < u := hu ▸ (by positivity)
    have hme (e : Finset α) (he : e ∈ H) : (H.erase e).card = m + t := by
      rw [card_erase_of_mem he, hsize]; omega
    let B := ((m + t).descFactorial t : ℝ) * exp (A * ((m : ℝ)⁻¹ - s⁻¹))
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hcount : ((deletionPaths H (t + 1)).card : ℝ) = u * ((m + t).descFactorial t : ℝ) := by
      rw [count_deletionPaths, hsize, show m + (t + 1) = (m + t) + 1 by omega,
        Nat.succ_descFactorial_succ, Nat.cast_mul]
      congr 1
      dsimp only [u]
      exact_mod_cast (by omega : m + t + 1 = H.card)
    have hvar : θ ^ 2 * (n / u) * (C * (n / u)) ≤ A * (s⁻¹ - u⁻¹) := by
      have he : s⁻¹ - u⁻¹ = (s * u)⁻¹ := by rw [hu]; field_simp; ring
      rw [he]
      have hs' : s ≤ u := by linarith
      have hA' : θ ^ 2 * (n / u) * (C * (n / u)) = A / u ^ 2 := by dsimp [A]; ring
      rw [hA', ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos hu₀) (mul_pos hs hu₀)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right hs' hu₀.le]) hA
    have hmu : (m : ℝ) ≤ u := by dsimp [u]; exact_mod_cast (by omega : m ≤ H.card)
    rw [sum_deletionPaths_succ]
    by_cases hg : boundedLoss V n C H
    · have hstep := exp_one_deletion V H hV hH hg (by omega) (le_trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hm₀ hmu) hC) (abs_nonneg θ)) hθ)
      calc
        _ ≤ ∑ e ∈ H, exp (θ * (matchLoss V H e - n / u)) * B := by
          apply sum_le_sum
          intro e he
          have h := ih (H.erase e) ((erase_subset e H).trans hH) (hme e he)
          rw [count_deletionPaths, hme e he, Nat.cast_add] at h
          simp only [stoppedLoss, ite_eq_left hg, mul_add, exp_add, ← mul_sum]
          exact mul_le_mul_of_nonneg_left h (exp_pos _).le
        _ ≤ (u * exp (θ ^ 2 * (n / u) * (C * (n / u)))) * B := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right hstep hB
        _ ≤ (u * exp (A * (s⁻¹ - u⁻¹))) * B := by gcongr
        _ = _ := by
          rw [hcount]
          dsimp only [B]
          rw [show A * ((m : ℝ)⁻¹ - u⁻¹) = A * (s⁻¹ - u⁻¹) + A * ((m : ℝ)⁻¹ - s⁻¹) by ring,
            exp_add]; ring
    · have hcnt := sum_deletionPaths_succ H t (fun _ => (1 : ℝ))
      simp only [sum_const, nsmul_eq_mul, mul_one] at hcnt
      simp only [stoppedLoss, ite_eq_right hg, mul_zero, exp_zero, sum_const, nsmul_eq_mul, mul_one]
      rw [← hcnt]
      apply le_mul_of_one_le_right (Nat.cast_nonneg _)
      exact one_le_exp (mul_nonneg hA (sub_nonneg.mpr (inv_anti₀ hm₀ hmu)))

end

/-! ## Overwhelming-probability control of the stopped deletion martingale -/

section
open Finset Real Filter Topology

private lemma two_mgf_tail {α : Type*} (S : Finset α) (X : α → ℝ) (l θ K : ℝ) (hθ : 0 ≤ θ)
    (h₁ : ∑ x ∈ S, exp (θ * X x) ≤ S.card * exp K)
    (h₂ : ∑ x ∈ S, exp (-θ * X x) ≤ S.card * exp K) :
    ((S.filter (fun x => l ≤ |X x|)).card : ℝ) / S.card ≤ 2 * exp (K - θ * l) := by
  classical
  by_cases hS : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hS]; simp [(exp_pos _).le]
  have hs : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hS)
  have h : ((S.filter (fun x => l ≤ |X x|)).card : ℝ) * exp (θ * l) ≤
      ∑ x ∈ S, (exp (θ * X x) + exp (-θ * X x)) := by
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    apply sum_le_sum
    intro x _
    split_ifs with he
    · rcases le_abs.mp he with h | h
      · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hθ)).trans
          (le_add_of_nonneg_right (exp_pos _).le)
      · have hd := mul_le_mul_of_nonneg_left h hθ
        rw [mul_neg, ← neg_mul] at hd
        exact (exp_le_exp.mpr hd).trans (le_add_of_nonneg_left (exp_pos _).le)
    · positivity
  rw [sum_add_distrib] at h
  rw [exp_sub, mul_div_assoc', div_le_div_iff₀ hs (exp_pos _)]
  linarith only [h, h₁, h₂]

/- **Two-sided stopped-deletion bound.** Start from any triple system $H$ contained in the
complete triple system on a finite set of $3n$ vertices. Delete $t$ distinct edges in uniform
order, leaving $m=|H|-t>0$. Let $X$ be the sum of centered matching-loss fractions, stopped
before a deletion from a graph with no perfect matching or any loss fraction larger than
$Cn/|H_i|$, where $H_i$ is the current graph. For $C,\theta\geq 0$ such that $\theta Cn/m\leq1$
and any real $l$, the probability of $|X|\geq l$ is at most
$2\exp(\theta^2 Cn^2(1/m-1/|H|)-\theta l)$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Sections 2–3, (16)–(18))][kahn2023shamir].
-/
private lemma stopped_loss_tail {α : Type*} [DecidableEq α] (V : Finset α) {n : ℕ}
    (hV : V.card = 3 * n)
    (H : Finset (Finset α)) (hH : H ⊆ V.powersetCard 3) {t m : ℕ} (hm : 0 < m)
    (hsize : H.card = m + t) {C θ l : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hbound : θ * (C * (n / (m : ℝ))) ≤ 1) :
    (((deletionPaths H t).filter (fun L => l ≤ |stoppedLoss V n C H L|)).card : ℝ) /
      (deletionPaths H t).card ≤
        2 * exp (θ ^ 2 * C * n ^ 2 * ((m : ℝ)⁻¹ - (H.card : ℝ)⁻¹) - θ * l) := by
  apply two_mgf_tail _ _ _ _ _ hθ
  · apply stopped_loss_mgf V hV H hH t hm hsize hC
    rwa [abs_of_nonneg hθ]
  · simpa only [neg_sq] using stopped_loss_mgf V hV H hH t hm hsize hC
      (by simpa only [abs_neg, abs_of_nonneg hθ] using hbound : |-θ| * (C * (n / (m : ℝ))) ≤ 1)

/-- **Stopped-loss estimate at every feasible late layer.** For fixed $C\geq0$ and $b>0$, take
$n$ sufficiently large and start from all triples on $3n$ vertices. For every feasible horizon
leaving at least $n$ edges, under a uniform ordered deletion path the probability that the absolute
stopped centered matching loss exceeds or equals $\sqrt{3n}\log(3n)$ is at most $n^{-b}$.
The process stops before deleting from a graph with zero matchings or with any matching-loss
fraction greater than $Cn$ divided by its current edge count.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Sections 2–3, (17))][kahn2023shamir]. -/
lemma stopped_loss_overwhelming (C : ℝ) (hC : 0 ≤ C) (b : ℝ) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ (t m : ℕ), n ≤ m → (3 * n).choose 3 = m + t →
      let V := (univ : Finset (Fin (3 * n)))
      let H := V.powersetCard 3
      (((deletionPaths H t).filter (fun L => √(3 * n : ℝ) * log (3 * n : ℝ) ≤
        |stoppedLoss V n C H L|)).card : ℝ) / (deletionPaths H t).card ≤ (n : ℝ) ^ (-b) := by
  let B := b + 1
  have hB : 0 < B := by dsimp [B]; linarith
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := Real.tendsto_sqrt_atTop.comp hnat
  have hlog := Real.tendsto_log_atTop.comp hnat
  filter_upwards [eventually_ge_atTop 1, hs.eventually_ge_atTop (B * C),
    hlog.eventually_ge_atTop (log 2 + B ^ 2 * C)] with n hn hBC hnlog
  intro t m hnm hK
  let V := (univ : Finset (Fin (3 * n)))
  let H := V.powersetCard 3
  let θ := B / √(n : ℝ)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsn := sqrt_pos.mpr hn₀
  have hm₀ : 0 < (m : ℝ) := hn₀.trans_le (Nat.cast_le.mpr hnm)
  have hθ : 0 ≤ θ := (div_pos hB hsn).le
  have hnm' : (n : ℝ) / m ≤ 1 := (div_le_one hm₀).mpr (Nat.cast_le.mpr hnm)
  have hθC : θ * (C * (n / (m : ℝ))) ≤ 1 := calc
    _ ≤ θ * (C * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnm' hC) hθ
    _ = (B * C) / √(n : ℝ) := by dsimp [θ]; ring
    _ ≤ 1 := (div_le_one hsn).mpr hBC
  have hcard : H.card = m + t := by simpa only [H, V, card_powersetCard, card_univ,
    Fintype.card_fin] using hK
  have h := stopped_loss_tail V (by simp [V]) H Subset.rfl (Nat.cast_pos.mp hm₀) hcard hC hθ hθC
    (l := √(3 * n : ℝ) * log (3 * n : ℝ))
  apply h.trans
  have hv : θ ^ 2 * C * n ^ 2 * ((m : ℝ)⁻¹ - (H.card : ℝ)⁻¹) ≤ B ^ 2 * C := by
    have hz : 0 ≤ θ ^ 2 * C * n ^ 2 := by positivity
    apply (mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))) hz).trans
    have hsq : θ ^ 2 * C * n ^ 2 * (m : ℝ)⁻¹ = B ^ 2 * C * (n / (m : ℝ)) := by
      dsimp [θ]
      rw [div_pow, sq_sqrt hn₀.le]
      field_simp
    rw [hsq]
    simpa using mul_le_mul_of_nonneg_left hnm' (mul_nonneg (sq_nonneg B) hC)
  have hθs : θ * √(n : ℝ) = B := div_mul_cancel₀ _ hsn.ne'
  have hL : 0 ≤ log (n : ℝ) := log_natCast_nonneg n
  have hmul : B * log n ≤ θ * (√(3 * n : ℝ) * log (3 * n : ℝ)) := by
    rw [← hθs, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hθ
    have h3n : (n : ℝ) ≤ 3 * n := by linarith
    exact mul_le_mul (sqrt_le_sqrt h3n) (log_le_log hn₀ h3n) hL (sqrt_nonneg _)
  rw [rpow_def_of_pos hn₀, ← exp_log (by norm_num : 0 < (2 : ℝ)), ← exp_add]
  apply exp_le_exp.mpr
  change log 2 + B ^ 2 * C ≤ log (n : ℝ) at hnlog
  dsimp only [B] at hv hmul
  linarith only [hnlog, hv, hmul]

end

/-! ## The first-failure argument for the logarithmic matching count -/

section
open Finset Real

private lemma erase_matching_count {α : Type*} [DecidableEq α] (V : Finset α)
    (H : Finset (Finset α)) {e : Finset α} (he : e ∈ H) (hV : e ⊆ V) (hne : e.Nonempty) :
    (matchings V (H.erase e)).card + matchWeight V H e = (matchings V H).card := by
  classical
  have hset : matchings V (H.erase e) = (matchings V H).filter (fun M => e ∉ M) := by
    ext M
    rw [mem_filter, mem_matchings, mem_matchings]
    constructor
    · rintro ⟨h, hpair, hcov⟩
      exact ⟨⟨h.trans (erase_subset _ _), hpair, hcov⟩, fun hM => notMem_erase _ _ (h hM)⟩
    · rintro ⟨⟨h, hd, hcov⟩, heM⟩
      exact ⟨fun x hx => mem_erase.mpr ⟨fun hxe => heM (hxe ▸ hx), h hx⟩, hd, hcov⟩
  rw [hset, matchWeight_eq_containing he hV hne, add_comm, card_filter_add_card_filter_not]

private lemma log_one_deletion {α : Type*} [DecidableEq α] (V : Finset α) (H : Finset (Finset α))
    {e : Finset α} (he : e ∈ H) (hV : e ⊆ V) (hne : e.Nonempty) (hΦ : (matchings V H).Nonempty)
    (hl : matchLoss V H e ≤ 1 / 2) :
    (matchings V (H.erase e)).Nonempty ∧ log (matchings V H).card - matchLoss V H e -
      2 * (matchLoss V H e) ^ 2 ≤ log (matchings V (H.erase e)).card := by
  let ξ := matchLoss V H e
  let Φ : ℝ := (matchings V H).card
  have hξ : 0 ≤ ξ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h₀ : 0 < Φ := Nat.cast_pos.mpr (card_pos.mpr hΦ)
  have hcnt : ((matchings V (H.erase e)).card : ℝ) + matchWeight V H e = Φ := by
    dsimp [Φ]; exact_mod_cast erase_matching_count V H he hV hne
  have hfac : ((matchings V (H.erase e)).card : ℝ) = Φ * (1 - ξ) := by
    change _ = Φ * (1 - matchWeight V H e / Φ)
    field_simp
    linarith only [hcnt]
  have hpos : 0 < 1 - ξ := by change ξ ≤ 1 / 2 at hl; linarith
  have hquad : -ξ - 2 * ξ ^ 2 ≤ log (1 - ξ) := by
    apply le_trans _ (one_sub_inv_le_log_of_pos hpos)
    field_simp
    change ξ ≤ 1 / 2 at hl
    nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg ξ)]
  have hres : 0 < ((matchings V (H.erase e)).card : ℝ) := hfac ▸ mul_pos h₀ hpos
  refine ⟨card_pos.mp (Nat.cast_pos.mp hres), ?_⟩
  rw [hfac, log_mul h₀.ne' hpos.ne']
  change log Φ - ξ - 2 * ξ ^ 2 ≤ _
  linarith only [hquad]

/-- **A matching lower bound along one deletion path.** Start with a triple system $H$ on $V$
that has a perfect matching. On a legal path of $t$ deletions let $m=|H|-t>0$. Suppose $C\geq0$,
$Cn/m\leq1/2$, and before every deletion there is a perfect matching and every edge carries at
most the fraction $Cn$ divided by the current edge count. Then the final graph has a perfect
matching. Its log matching count is at least the initial log count minus the predictable drift,
the stopped centered loss, and $2C^2n^2(1/m-1/|H|)$. Here $n$ is a natural parameter of the
loss bound; for perfect triple matchings on $3n$ vertices it is the number of edges per matching.

Source: [J. Kahn, *Asymptotics for Shamir's problem*
(Section 2, (6), (16)–(19))][kahn2023shamir]. -/
lemma log_count_good_path {α : Type*} [DecidableEq α] (V : Finset α) {n : ℕ}
    (H : Finset (Finset α)) (hH : H ⊆ V.powersetCard 3) (C : ℝ) (hC : 0 ≤ C) {m t : ℕ}
    (hm : 0 < m) (hsize : H.card = m + t) (hsmall : C * (n / (m : ℝ)) ≤ 1 / 2)
    (L : List (Finset α)) (hL : L ∈ deletionPaths H t)
    (hgood : ∀ s < t, boundedLoss V n C (remaining H (L.take s)))
    (hΦ : (matchings V H).Nonempty) :
    (matchings V (remaining H L)).Nonempty ∧
      log (matchings V H).card - deletionDrift n H.card t - stoppedLoss V n C H L -
        2 * C ^ 2 * n ^ 2 * ((m : ℝ)⁻¹ - (H.card : ℝ)⁻¹) ≤
          log (matchings V (remaining H L)).card := by
  classical
  induction t generalizing H L with
  | zero =>
    obtain rfl := mem_singleton.mp hL
    simpa [remaining, deletionDrift, stoppedLoss, hsize] using hΦ
  | succ t ih =>
    obtain ⟨e, he, hLs⟩ := mem_biUnion.mp hL
    obtain ⟨ys, hys, rfl⟩ := mem_image.mp hLs
    let H' := H.erase e
    let k : ℝ := H.card
    let s : ℝ := H'.card
    let g := n / k
    let ξ := matchLoss V H e
    have hcard : H'.card = m + t := by rw [show H' = _ from rfl, card_erase_of_mem he, hsize]; omega
    have hrel : k = s + 1 := by dsimp [k, s]; rw [hcard, hsize]; push_cast; ring
    have hs : 0 < s := by dsimp [s]; rw [hcard]; exact_mod_cast (by omega : 0 < m + t)
    have hk : 0 < k := by linarith
    have hg := hgood 0 (Nat.succ_pos _)
    change boundedLoss V n C H at hg
    have hξ := hg.2 e he
    have hξ₀ : 0 ≤ ξ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hmk : (m : ℝ) ≤ k := by dsimp [k]; exact_mod_cast (by omega : m ≤ H.card)
    have hδ := div_le_div_of_nonneg_left (Nat.cast_nonneg n) (Nat.cast_pos.mpr hm) hmk
    obtain ⟨hP, hlog⟩ := log_one_deletion V H he (mem_powersetCard.mp (hH he)).1 (card_pos.mp
      (by rw [(mem_powersetCard.mp (hH he)).2]; decide)) hΦ
      (hξ.trans ((mul_le_mul_of_nonneg_left hδ hC).trans hsmall))
    have ht := ih H' ((erase_subset _ _).trans hH) hcard ys hys
      (fun i hi => hgood (i + 1) (Nat.succ_lt_succ hi)) hP
    have hDr : deletionDrift n H.card (t + 1) = g + deletionDrift n H'.card t := by
      rw [deletionDrift, sum_range_succ', deletionDrift, add_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [hsize, hcard, show m + (t + 1) - (i + 1) = m + t - i by omega]
    have hvar : ξ ^ 2 ≤ (C ^ 2 * n ^ 2) * (s⁻¹ - k⁻¹) := by
      have he' : s⁻¹ - k⁻¹ = 1 / (s * k) := by rw [hrel]; field_simp; ring
      rw [he']
      apply (pow_le_pow_left₀ hξ₀ hξ 2).trans
      change (C * (n / k)) ^ 2 ≤ _
      rw [mul_pow, div_pow, mul_div_assoc', mul_one_div,
        div_le_div_iff₀ (sq_pos_of_pos hk) (mul_pos hs hk)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right (by linarith : s ≤ k) hk.le]
    refine ⟨ht.1, ?_⟩
    rw [hDr, stoppedLoss, ite_eq_left hg]
    change log (matchings V H).card - (g + deletionDrift n H'.card t) -
      ((ξ - g) + stoppedLoss V n C H' ys) - 2 * C ^ 2 * n ^ 2 * ((m : ℝ)⁻¹ - k⁻¹) ≤
      log (matchings V (remaining H' ys)).card
    change log _ - ξ - 2 * ξ ^ 2 ≤ log (matchings V H').card at hlog
    have hend := ht.2
    change log (matchings V H').card - deletionDrift n H'.card t - stoppedLoss V n C H' ys -
      2 * C ^ 2 * n ^ 2 * ((m : ℝ)⁻¹ - s⁻¹) ≤ _ at hend
    linarith only [hlog, hend, hvar]

end

end MathlibExt.Combinatorics.Shamir
