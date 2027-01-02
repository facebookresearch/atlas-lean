/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import MathlibExt.Combinatorics.Shamir.Avoidance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The isolated-vertex obstruction below the matching threshold -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Counting sets of isolated vertices in the uniform hypergraph -/

section
open Finset

private lemma avoids_iff {α : Type*} [DecidableEq α] {V S : Finset α}
    {E : Finset (Finset α)} {r k : ℕ} (hE : E ∈ (V.powersetCard r).powersetCard k)
    (hS : S ⊆ V) : S ⊆ V \ E.biUnion id ↔ E ⊆ (V \ S).powersetCard r := by
  obtain ⟨hEV, _⟩ := mem_powersetCard.mp hE
  constructor
  · intro h e he
    obtain ⟨heV, her⟩ := mem_powersetCard.mp (hEV he)
    exact mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨heV hx,
      fun hxS => (mem_sdiff.mp (h hxS)).2 (mem_biUnion.mpr ⟨e, he, hx⟩)⟩, her⟩
  · intro h x hx
    refine mem_sdiff.mpr ⟨hS hx, ?_⟩
    intro hxE
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hxE
    exact (mem_sdiff.mp ((mem_powersetCard.mp (h he)).1 hxe)).2 hx

-- Summing binomial coefficients of the isolation count gives all its factorial moments.
private lemma sum_choose_isolated {α : Type*} [DecidableEq α] (V : Finset α) (r k t : ℕ) :
    ∑ E ∈ (V.powersetCard r).powersetCard k, (V \ E.biUnion id).card.choose t =
      V.card.choose t * ((V.card - t).choose r).choose k := by
  classical
  let F := (V.powersetCard r).powersetCard k
  let T := V.powersetCard t
  let R := fun (E : Finset (Finset α)) (S : Finset α) => S ⊆ V \ E.biUnion id
  have above (E : Finset (Finset α)) :
      T.bipartiteAbove R E = (V \ E.biUnion id).powersetCard t := by
    ext S
    simp only [bipartiteAbove, T, R, mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans sdiff_subset, h.2⟩, h.1⟩⟩
  have below (S : Finset α) (hS : S ∈ T) :
      F.bipartiteBelow R S = ((V \ S).powersetCard r).powersetCard k := by
    ext E
    change (E ∈ F.filter (fun E => S ⊆ V \ E.biUnion id)) ↔ _
    rw [mem_filter]
    constructor
    · rintro ⟨hE, ha⟩
      exact mem_powersetCard.mpr ⟨(avoids_iff hE (mem_powersetCard.mp hS).1).mp ha,
        (mem_powersetCard.mp hE).2⟩
    · intro hE
      obtain ⟨heS, hek⟩ := mem_powersetCard.mp hE
      have hF : E ∈ F := mem_powersetCard.mpr
        ⟨fun e he => mem_powersetCard.mpr ⟨(mem_powersetCard.mp (heS he)).1.trans sdiff_subset,
          (mem_powersetCard.mp (heS he)).2⟩, hek⟩
      exact ⟨hF, (avoids_iff hF (mem_powersetCard.mp hS).1).mpr heS⟩
  calc
    _ = ∑ E ∈ F, (T.bipartiteAbove R E).card := by simp [above, F]
    _ = ∑ S ∈ T, (F.bipartiteBelow R S).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ = ∑ _S ∈ T, ((V.card - t).choose r).choose k := by
      apply sum_congr rfl
      intro S hS
      rw [below S hS, card_powersetCard, card_powersetCard, card_sdiff_of_subset
        (mem_powersetCard.mp hS).1, (mem_powersetCard.mp hS).2]
    _ = _ := by simp [T]

end

/-! ## Avoiding one or two specified vertices at the isolation threshold -/

section
open Filter Topology

private lemma choose_three {m : ℕ} (hm : 2 ≤ m) :
    (m.choose 3 : ℝ) = m * (m - 1) * (m - 2) / 6 := by
  have h : (m.choose 3 : ℝ) * 3 = (m.choose 2 : ℝ) * (m - 2 : ℝ) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_sub hm]
    exact_mod_cast Nat.choose_succ_right_eq m 2
  rw [Nat.cast_choose_two] at h
  linarith

private noncomputable def triples (x : ℝ) := x * (x - 1) * (x - 2) / 6

private lemma triple_rates {x s : ℝ} (hx : 10 ≤ x) (hs : s = 1 ∨ s = 2) :
    x ^ 2 < triples (3 * x - s) ∧
    (s * x - 10) * triples (3 * x) ≤
      x ^ 2 * (triples (3 * x) - triples (3 * x - s)) ∧
    x ^ 2 * (triples (3 * x) - triples (3 * x - s)) ≤
      (s * x + 10) * (triples (3 * x - s) - x ^ 2) := by
  obtain ⟨y, hy, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rcases hs with rfl | rfl <;> unfold triples <;> refine ⟨?_, ?_, ?_⟩
  all_goals first | apply sub_pos.mp | apply sub_nonneg.mp
  all_goals ring_nf
  all_goals positivity

-- One estimate works for both factorial moments, without replacing the sample by iid draws.
private lemma isolated_log_error {n s k : ℕ} (hn : 10 ≤ n) (hs : s = 1 ∨ s = 2) (hk : k ≤ n ^ 2) :
    |Real.log ((((3 * n - s).choose 3).choose k : ℝ) / ((3 * n).choose 3).choose k) +
      k * (s / (n : ℝ))| ≤ 10 * (k : ℝ) / n ^ 2 := by
  let a := (3 * n).choose 3
  let b := (3 * n - s).choose 3
  have hsn : s ≤ 3 * n := by omega
  have ha : (a : ℝ) = triples (3 * n) := by
    simpa [a, triples] using choose_three (m := 3 * n) (by omega)
  have hb : (b : ℝ) = triples (3 * n - s) := by
    simpa [b, triples, Nat.cast_sub hsn] using choose_three (m := 3 * n - s) (by omega)
  have hba : b ≤ a := Nat.choose_le_choose 3 (Nat.sub_le ..)
  have hs' : (s : ℝ) = 1 ∨ (s : ℝ) = 2 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨hb₂, hl, hu⟩ := triple_rates (by exact_mod_cast hn : (10 : ℝ) ≤ n) hs'
  rw [← hb] at hb₂
  rw [← ha, ← hb] at hl hu
  have hkb : k < b := hk.trans_lt (by exact_mod_cast hb₂)
  have hgap : (0 : ℝ) < b - k := sub_pos.mpr (by exact_mod_cast hkb)
  have ha₀ : (0 : ℝ) < a := by exact_mod_cast (Nat.zero_le k).trans_lt (hkb.trans_le hba)
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk' : (k : ℝ) ≤ n ^ 2 := by exact_mod_cast hk
  have hu' : (n : ℝ) ^ 2 * (a - (b : ℝ)) ≤ (s * n + 10) * (b - (k : ℝ)) := by
    exact hu.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h₁ : (a - (b : ℝ)) / (b - (k : ℝ)) ≤ s / (n : ℝ) + 10 / n ^ 2 := by
    field_simp
    linarith
  have h₂ : s / (n : ℝ) - 10 / n ^ 2 ≤ (a - (b : ℝ)) / a := by
    field_simp
    linarith
  obtain ⟨hL, hU⟩ := log_choose_ratio_bounds hkb hba
  change |Real.log ((b.choose k : ℝ) / a.choose k) + k * (s / (n : ℝ))| ≤ _
  rw [abs_le]
  simp only [neg_div] at hL hU
  have h₁' := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) k)
  have h₂' := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) k)
  simp only [div_eq_mul_inv] at h₁' h₂' hL hU ⊢
  constructor <;> linarith only [h₁', h₂', hL, hU]

private lemma floor_sample_bounds {n : ℕ} {c : ℝ} (hn : 10 ≤ n) (hc : 0 < c) (hc' : c ≤ 1) :
    let k := ⌊c * n * Real.log n⌋₊
    (k : ℝ) ≤ n * Real.log n ∧ k ≤ n ^ 2 := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog := Real.log_nonneg hn₁
  have h₁ := Nat.floor_le (mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg n)) hlog)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg n)) hlog
  simp only [one_mul] at h₂
  refine ⟨h₁.trans h₂, ?_⟩
  have hb := (h₁.trans h₂).trans (mul_le_mul_of_nonneg_left
    (Real.log_le_self (Nat.cast_nonneg n)) (Nat.cast_nonneg n))
  simpa only [sq, ← Nat.cast_mul, Nat.cast_le] using hb

private lemma sample_lt_avoiding_triples {n s : ℕ} {c : ℝ} (hn : 10 ≤ n) (hs : s = 1 ∨ s = 2)
    (hc : 0 < c) (hc' : c ≤ 1) : ⌊c * n * Real.log n⌋₊ < (3 * n - s).choose 3 := by
  have hs' : (s : ℝ) = 1 ∨ (s : ℝ) = 2 := by rcases hs with rfl | rfl <;> norm_num
  have h := (triple_rates (by exact_mod_cast hn : (10 : ℝ) ≤ n) hs').1
  have hsn : s ≤ 3 * n := by omega
  have he : ((3 * n - s).choose 3 : ℝ) = triples (3 * n - s) := by
    simpa [triples, Nat.cast_sub hsn] using choose_three (m := 3 * n - s) (by omega)
  rw [← he] at h
  exact (floor_sample_bounds hn hc hc').2.trans_lt (by exact_mod_cast h)

private lemma tendsto_normalized_avoidance {s : ℕ} (hs : s = 1 ∨ s = 2) {c : ℝ} (hc : 0 < c)
    (hc' : c ≤ 1) :
    Tendsto (fun n : ℕ => let k := ⌊c * n * Real.log n⌋₊
      ((((3 * n - s).choose 3).choose k : ℝ) / ((3 * n).choose 3).choose k) *
        Real.exp (s * c * Real.log n)) atTop (𝓝 1) := by
  let k := fun n : ℕ => ⌊c * n * Real.log n⌋₊
  let q := fun n : ℕ => (((3 * n - s).choose 3).choose (k n) : ℝ) /
    ((3 * n).choose 3).choose (k n)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero.comp hnat
  have hlim : Tendsto (fun n : ℕ => Real.log (q n) + s * c * Real.log n) atTop (𝓝 0) := by
    have hbnd : Tendsto (fun n : ℕ => 10 * (Real.log n / n) + s / (n : ℝ)) atTop (𝓝 0) := by
      simpa using (hlog.const_mul 10).add (tendsto_const_nhds (x := (s : ℝ)) |>.div_atTop hnat)
    apply squeeze_zero_norm' _ hbnd
    filter_upwards [eventually_ge_atTop 10] with n hn
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog₀ := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
    obtain ⟨hk₁, hk₂⟩ := floor_sample_bounds hn hc hc'
    have hfl : (k n : ℝ) ≤ c * n * Real.log n := Nat.floor_le (by positivity)
    have hfr : c * n * Real.log n < (k n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsc : 0 ≤ (s : ℝ) / n := by positivity
    have hscale : (c * n * Real.log n - k n) * (s / (n : ℝ)) =
        s * c * Real.log n - k n * (s / (n : ℝ)) := by field_simp
    have hlow := mul_nonneg (sub_nonneg.mpr hfl) hsc
    have hupp := mul_le_mul_of_nonneg_right (by linarith : c * n * Real.log n - k n ≤ 1) hsc
    rw [hscale] at hlow hupp
    have he₁ := abs_le.mp (isolated_log_error hn hs hk₂)
    change -(10 * (k n : ℝ) / n ^ 2) ≤ Real.log (q n) + k n * (s / (n : ℝ)) ∧ _ at he₁
    have herr : 10 * (k n : ℝ) / n ^ 2 ≤ 10 * (Real.log n / n) := by
      field_simp
      nlinarith only [hk₁]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [he₁.1, he₁.2]
  have he := Real.continuous_exp.continuousAt.tendsto.comp hlim
  refine (by simpa only [Function.comp_def, Real.exp_zero] using he :
    Tendsto (fun n => Real.exp (Real.log (q n) + s * c * Real.log n)) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 10] with n hn
  have hkb := (sample_lt_avoiding_triples hn hs hc hc').le
  have hka := hkb.trans (Nat.choose_le_choose 3 (Nat.sub_le (3 * n) s))
  have hq : 0 < q n := div_pos (by exact_mod_cast Nat.choose_pos hkb)
    (by exact_mod_cast Nat.choose_pos hka)
  rw [Real.exp_add, Real.exp_log hq]

end

/-! ## A second-moment obstruction to covering every vertex -/

section
open Finset

private lemma count_le_quadratic {α : Type*} (F : Finset α) (I : α → ℕ)
    (P : α → Prop) [DecidablePred P] (hP : ∀ E ∈ F, P E → I E = 0) (z : ℝ) :
    ((F.filter P).card : ℝ) ≤ F.card + (z ^ 2 - 2 * z) * (∑ E ∈ F, (I E : ℝ)) +
      2 * z ^ 2 * (∑ E ∈ F, ((I E).choose 2 : ℝ)) := by
  calc
    _ = ∑ E ∈ F, (if P E then (1 : ℝ) else 0) := by simp
    _ ≤ ∑ E ∈ F, (1 - z * I E) ^ 2 := by
      apply sum_le_sum
      intro E hE
      by_cases h : P E
      · simp [h, hP E hE h]
      · simpa [h] using sq_nonneg (1 - z * (I E : ℝ))
    _ = ∑ E ∈ F, (1 + (z ^ 2 - 2 * z) * I E + 2 * z ^ 2 * ((I E).choose 2 : ℝ)) := by
      apply sum_congr rfl
      intro E _
      rw [Nat.cast_choose_two]
      ring
    _ = _ := by simp [sum_add_distrib, mul_sum]

-- The normalizing factor can be chosen without dividing by the actual expected count.
private lemma cover_count_bound {α : Type*} [DecidableEq α] (V : Finset α) (r k : ℕ)
    (P : Finset (Finset α) → Prop) [DecidablePred P]
    (hP : ∀ E ∈ (V.powersetCard r).powersetCard k, P E → V \ E.biUnion id = ∅) (z : ℝ) :
    ((((V.powersetCard r).powersetCard k).filter P).card : ℝ) ≤
      (V.card.choose r).choose k + (z ^ 2 - 2 * z) *
        (V.card * (((V.card - 1).choose r).choose k : ℝ)) +
      z ^ 2 * (V.card * ((V.card : ℝ) - 1) * (((V.card - 2).choose r).choose k : ℝ)) := by
  let F := (V.powersetCard r).powersetCard k
  let I := fun E : Finset (Finset α) => (V \ E.biUnion id).card
  have h₁ : (∑ E ∈ F, (I E : ℝ)) = V.card * (((V.card - 1).choose r).choose k : ℝ) := by
    exact_mod_cast (by simpa [I, F] using sum_choose_isolated V r k 1 :
      ∑ E ∈ F, I E = V.card * ((V.card - 1).choose r).choose k)
  have h₂ : (∑ E ∈ F, ((I E).choose 2 : ℝ)) = (V.card.choose 2 : ℝ) *
      (((V.card - 2).choose r).choose k : ℝ) := by exact_mod_cast sum_choose_isolated V r k 2
  have h := count_le_quadratic F I P (fun E hE hp => by simp [I, hP E hE hp]) z
  rw [h₁, h₂, Nat.cast_choose_two] at h
  simp only [F, card_powersetCard] at h
  linarith only [h]

end

/-! ## The isolated-vertex obstruction below the threshold -/

section
open Filter Topology Finset

private lemma tendsto_scale {c : ℝ} (hc : c < 1) :
    Tendsto (fun n : ℕ => Real.exp (c * Real.log n) / (3 * n)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_neg_atTop (sub_pos.mpr hc)).comp hnat
  have h := hp.div_const 3
  refine (by simpa only [Function.comp_apply, zero_div] using h :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - c)) / 3) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show -(1 - c) = c - 1 by ring, Real.rpow_sub hn', Real.rpow_one,
    Real.rpow_def_of_pos hn', mul_comm (Real.log n) c]
  ring

open Classical in
/-- **Subcritical obstruction from isolated vertices.** Fix $0<c<1$. In the uniform triple system
with $\lfloor cn\log n\rfloor$ edges on $3n$ vertices, the probability of any event implying
coverage of every vertex tends to zero. The event may vary with $n$ and must imply coverage on
each feasible layer. Fractions on empty layers are zero.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 1, isolation
obstruction)][kahn2023shamir]. -/
lemma subcritical_cover (P : (n : ℕ) → Finset (Finset (Fin (3 * n))) → Prop)
    (hP : ∀ n k E, E ∈ ((univ : Finset (Fin (3 * n))).powersetCard 3).powersetCard k →
      P n E → (univ : Finset (Fin (3 * n))) \ E.biUnion id = ∅)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    Tendsto (fun n : ℕ => let k := ⌊c * n * Real.log n⌋₊
      let F := ((univ : Finset (Fin (3 * n))).powersetCard 3).powersetCard k
      ((F.filter (P n)).card : ℝ) / F.card) atTop (𝓝 0) := by
  let k := fun n : ℕ => ⌊c * n * Real.log n⌋₊
  let D := fun n : ℕ => ((3 * n).choose 3).choose (k n)
  let q := fun (s n : ℕ) => (((3 * n - s).choose 3).choose (k n) : ℝ) / D n
  let e := fun n : ℕ => Real.exp (c * Real.log n)
  let v := fun n : ℕ => 3 * (n : ℝ)
  let z := fun n : ℕ => e n / v n
  have h₁ : Tendsto (fun n => q 1 n * e n) atTop (𝓝 1) := by
    simpa [q, e, D, k] using tendsto_normalized_avoidance (Or.inl rfl : 1 = 1 ∨ 1 = 2) hc hc'.le
  have h₂ : Tendsto (fun n => q 2 n * (e n) ^ 2) atTop (𝓝 1) := by
    have h := tendsto_normalized_avoidance (Or.inr rfl : 2 = 1 ∨ 2 = 2) hc hc'.le
    simpa only [Nat.cast_ofNat, mul_assoc, two_mul, Real.exp_add, add_mul, sq, q, D, k, e] using h
  have hv : Tendsto v atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
  have hz : Tendsto z atTop (𝓝 0) := tendsto_scale hc'
  have hbound : Tendsto (fun n => 1 + (z n - 2) * (q 1 n * e n) +
      (1 - (v n)⁻¹) * (q 2 n * (e n) ^ 2)) atTop (𝓝 0) := by
    have h := ((hz.sub_const 2).mul h₁ |>.const_add 1).add
      ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub hv.inv_tendsto_atTop).mul h₂)
    norm_num at h
    exact h
  apply squeeze_zero' _ _ hbound
  · filter_upwards with n using div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop 10] with n hn
  let V := (univ : Finset (Fin (3 * n)))
  let F := (V.powersetCard 3).powersetCard (k n)
  have hvn : V.card = 3 * n := by simp [V]
  have hF : F.card = D n := by simp [F, D, hvn]
  have hn₀ : (0 : ℝ) < v n := by dsimp [v]; positivity
  have hkb := sample_lt_avoiding_triples hn (Or.inl rfl : 1 = 1 ∨ 1 = 2) hc hc'.le
  have hD : (0 : ℝ) < D n := by
    exact_mod_cast Nat.choose_pos (hkb.le.trans (Nat.choose_le_choose 3 (Nat.sub_le ..)))
  have h := cover_count_bound V 3 (k n) (P n) (hP n (k n)) (z n)
  change ((F.filter (P n)).card : ℝ) / F.card ≤ _
  rw [hF, div_le_iff₀ hD]
  apply h.trans
  simp only [hvn, Nat.cast_mul, Nat.cast_ofNat]
  change D n + (z n ^ 2 - 2 * z n) * (v n * _) + z n ^ 2 * (v n * (v n - 1) * _) ≤ _
  dsimp only [z, q]
  apply le_of_eq
  field_simp

end

end MathlibExt.Combinatorics.Shamir
