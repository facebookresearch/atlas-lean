/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Select
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform estimates on small neighbourhoods of a census

A sequence of counterexamples can be checked against a single fixed ultrafilter. This allows
simultaneous passage to the limit in bounded observables without enumerating the observables.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census

noncomputable section

open Finset Occupancy Filter Topology

-- Pass from eventual implications along all admissible sequences to a uniform eventual
-- implication.
theorem uniform_witness {β : ℕ → Type} {P Q : ∀ n, β n → Prop}
    (h : ∀ (N : ℕ → ℕ) (f : ∀ k, β (N k)), Tendsto N (hyperfilter ℕ : Filter ℕ) atTop →
      (∀ k, P (N k) (f k)) → ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), Q (N k) (f k)) :
    ∀ᶠ n : ℕ in atTop, ∀ b, P n b → Q n b := by
  by_contra hh
  rw [not_eventually,frequently_atTop] at hh
  push Not at hh
  choose N hN b hb hbad using hh
  have ht := (tendsto_atTop_mono hN tendsto_id).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨k,hk⟩ := (h N b ht hb).exists
  exact hbad k hk

variable {n : ℕ} {x y : Census n} {s : Scale}

/-- Size of a neighbourhood in units of individual occurrences. -/
def separation (y x : Census n) := y.spent x + x.waiting + x.trash

-- Bound the components of separation from a quiet centre in the specified neighbourhood.
theorem Scale.Near.bounds (h : s.Near y x) (hy : y.Quiet) :
    y.spent x ≤ y.separation x ∧ (x.waiting:ℝ) ≤ y.separation x ∧
      (x.trash:ℝ) ≤ y.separation x ∧ |(x.mass:ℝ)-y.mass| ≤ 6*y.separation x := by
  have hw := Nat.cast_nonneg (α := ℝ) x.waiting
  have ht := Nat.cast_nonneg (α := ℝ) x.trash
  have he := h.1.spent_nonneg
  have ha := abs_le.mp h.1.spent_bounds.1
  have hb := abs_le.mp h.1.spent_bounds.2.1
  simp only [separation,mass,hy.2,Nat.cast_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,abs_le]
  refine ⟨by linarith,by linarith,by linarith,?_,?_⟩ <;> linarith

/-- A pair of censuses and a frozen test at a given population size. -/
structure Sample (n : ℕ) where
  /-- The centre of the neighbourhood. -/
  centre : Census n
  /-- The nearby census. -/
  state : Census n
  /-- The frozen affine test. -/
  toll : Toll

-- When populations diverge along the chosen filter, separation in `Near` divided by population
-- tends to zero.
theorem small_separation {N : ℕ → ℕ} (hN : Tendsto N (hyperfilter ℕ : Filter ℕ) atTop)
    {Y X : ∀ k, Census (N k)} (h : ∀ k, s.Near (Y k) (X k)) :
    Tendsto (fun k => (Y k).separation (X k) / (N k:ℝ)) (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
  have hn : Tendsto (fun k => (N k:ℝ)) (hyperfilter ℕ : Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hn.eventually (eventually_gt_atTop (s.δ / ε^2)),
    hn.eventually (eventually_gt_atTop 0)] with k hk hn'
  have h₀ := (h k).1.spent_nonneg
  have h₁ : 0 ≤ (Y k).separation (X k) := by unfold separation; positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg h₁ hn'.le),div_lt_iff₀ hn']
  rw [div_lt_iff₀ (by positivity)] at hk
  by_contra! hh
  have hs : ((Y k).separation (X k))^2 ≤ s.δ * (N k:ℝ) := (h k).2.2
  linarith only [hs,pow_le_pow_left₀ (mul_nonneg hε.le hn'.le) hh 2,
    mul_lt_mul_of_pos_right hk hn']

-- Under `Below`, split the score change of a quadratically bounded test at `K ≥ 1` into an
-- expenditure term and a fifth-moment tail.
theorem Below.quadratic_diff (h : x.Below y) {f : TestFn} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i j, |f i j| ≤ B * ((i : ℝ) + j) ^ 2) {K : ℝ} (hK : 1 ≤ K) :
    |x.score f - y.score f| ≤ 2*B*K^2*y.spent x +
      (2*B/K)*y.score (fun i j => ((i:ℝ)+j)^5) := by
  have hkn : 0 < K := by linarith
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left h.spent_bounds.2.2.2
    (show 0 ≤ 2*B*K^2 by positivity)) _)
  unfold volume score
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun v _ => ?_)
  dsimp only
  let u := (x.d v true:ℝ) + x.d v false
  let d := (y.d v true:ℝ) + y.d v false
  have hu : 0 ≤ u := by unfold u; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have h₁ := h.tokens v true
  have h₂ := h.tokens v false
  have hud : u ≤ d := by unfold u d; exact_mod_cast Nat.add_le_add h₁ h₂
  have h₀ : 0 ≤ 2*B*K^2*(d-u) := mul_nonneg (by positivity) (sub_nonneg.mpr hud)
  have h₃ : 0 ≤ 2*B/K*d^5 := by positivity
  change _ ≤ 2*B*K^2*(d-u) + 2*B/K*d^5
  by_cases he : x.d v true = y.d v true ∧ x.d v false = y.d v false
  · rw [he.1,he.2,sub_self,abs_zero]; exact add_nonneg h₀ h₃
  refine le_trans (abs_sub _ _) ((add_le_add (hf _ _) (hf _ _)).trans ?_)
  have hh : 1 ≤ d-u := by
    unfold u d
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : 1 + (x.d v true+x.d v false) ≤ y.d v true+y.d v false)
  have he' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hud 2) hB
  change B*u^2 + B*d^2 ≤ _
  rcases le_total d K with hdk|hkd
  · have hh' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hdk 2) hB
    linarith only [hh',he',h₃,mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*B*K^2 by positivity)]
  · have ht : K*d^2 ≤ d^5 := (mul_le_mul_of_nonneg_right hkd (sq_nonneg d)).trans
      (by rw [← pow_succ']; exact pow_le_pow_right₀ (hK.trans hkd) (by decide))
    have hs : 2*B*d^2 ≤ 2*B/K*d^5 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hkn]
      linarith only [mul_le_mul_of_nonneg_left ht hB]
    linarith only [hs,h₀,he']

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census
