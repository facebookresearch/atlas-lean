/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Neighbour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing bounded statistics along nearby sequences of censuses
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census

noncomputable section

open Finset Occupancy Filter Topology

-- Every eventually bounded real observable converges along the chosen filter.
private theorem compact_limit {a b : ℝ} (f : ℕ → ℝ)
    (h : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), f k ∈ Set.Icc a b) :
    ∃ c ∈ Set.Icc a b, Tendsto f (hyperfilter ℕ : Filter ℕ) (𝓝 c) :=
  isCompact_Icc.ultrafilter_le_nhds ((hyperfilter ℕ).map f) (le_principal_iff.mpr h)

-- Transfer convergence along the fixed filter when the difference vanishes.
private theorem transport_limit {f g : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto f (hyperfilter ℕ : Filter ℕ) (𝓝 a))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), |g k - f k| ≤ ε) :
    Tendsto g (hyperfilter ℕ : Filter ℕ) (𝓝 a) := by
  have hd : Tendsto (fun k => g k - f k) (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [he (ε/2) (by positivity)] with k hk
    rw [Real.dist_eq,sub_zero]; linarith
  simpa only [sub_add_cancel,zero_add] using hd.add hf

/-- Two real sequences converging to the same finite limit along the selected filter. -/
def Aligned (f g : ℕ → ℝ) : Prop :=
  ∃ a, Tendsto f (hyperfilter ℕ : Filter ℕ) (𝓝 a) ∧
    Tendsto g (hyperfilter ℕ : Filter ℕ) (𝓝 a)

namespace Aligned

variable {f g a b : ℕ → ℝ}

-- Addition preserves the relation.
theorem add (h : Aligned f g) (h' : Aligned a b) :
    Aligned (fun k => f k + a k) (fun k => g k + b k) := by
  obtain ⟨u,hu,hu'⟩ := h
  obtain ⟨v,hv,hv'⟩ := h'
  exact ⟨u+v,hu.add hv,hu'.add hv'⟩

-- Subtraction preserves the relation.
theorem sub (h : Aligned f g) (h' : Aligned a b) :
    Aligned (fun k => f k - a k) (fun k => g k - b k) := by
  obtain ⟨u,hu,hu'⟩ := h
  obtain ⟨v,hv,hv'⟩ := h'
  exact ⟨u-v,hu.sub hv,hu'.sub hv'⟩

-- Multiplication preserves the relation.
theorem mul (h : Aligned f g) (h' : Aligned a b) :
    Aligned (fun k => f k * a k) (fun k => g k * b k) := by
  obtain ⟨u,hu,hu'⟩ := h
  obtain ⟨v,hv,hv'⟩ := h'
  exact ⟨u*v,hu.mul hv,hu'.mul hv'⟩

-- Negation preserves the relation.
theorem neg (h : Aligned f g) : Aligned (fun k => -f k) (fun k => -g k) := by
  obtain ⟨u,hu,hu'⟩ := h
  exact ⟨-u,hu.neg,hu'.neg⟩

-- Constants are aligned with themselves.
theorem const (c : ℝ) : Aligned (fun _ => c) (fun _ => c) :=
  ⟨c,tendsto_const_nhds,tendsto_const_nhds⟩

-- A bounded sequence is aligned with itself.
theorem bounded {B : ℝ} (h : ∀ k, |f k| ≤ B) : Aligned f f := by
  obtain ⟨c,_,hc⟩ := compact_limit (a := -B) (b := B) f
    (Eventually.of_forall fun k => abs_le.mp (h k))
  exact ⟨c,hc,hc⟩

-- Aligned sequences can be compared with arbitrarily small constant loss.
theorem le (h : Aligned f g) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), f k ≤ g k + r := by
  obtain ⟨a,hf,hg⟩ := h
  filter_upwards [(tendsto_order.mp (hf.sub hg)).2 r (by linarith)] with k hk
  linarith

-- The relation is unaffected by eventual equality.
theorem congr (h : Aligned f g) (ha : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), f k = a k)
    (hb : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), g k = b k) : Aligned a b := by
  obtain ⟨u,hu,hv⟩ := h
  exact ⟨u,hu.congr' ha,hv.congr' hb⟩

end Aligned

variable {N : ℕ → ℕ} {Y X : ∀ k, Census (N k)} {s : Scale} {M m : ℝ}

/-- Uniform bounds required at the start of an episode. -/
structure Interior {n : ℕ} (x : Census n) (m M : ℝ) : Prop where
  /-- Enough positions remain. -/
  lower : m*n ≤ x.mass
  /-- The population-normalised number of unmatched positions is bounded. -/
  upper : (x.mass:ℝ) ≤ M*n
  /-- Fifth moment bound, including all pure variables. -/
  moment : x.score (fun i j => ((i:ℝ)+j)^5) ≤ M*n
  /-- Opposite-sign pair bound with slack parameter `m`. -/
  gap : 2*(x.a:ℝ)*x.score opp ≤ (1-m)*(x.mass:ℝ)^2

/-- A sequence of nearby censuses with quiet, interior centres and growing population. -/
structure Nearby (s : Scale) (m M : ℝ) (N : ℕ → ℕ) (Y X : ∀ k, Census (N k)) : Prop where
  /-- Population tends to infinity. -/
  grows : Tendsto N (hyperfilter ℕ : Filter ℕ) atTop
  /-- Densities are bounded away from zero. -/
  pos : 0 < m
  /-- Moment upper bound is positive. -/
  bound : 0 < M
  /-- All centres have bounded densities and moments. -/
  core : ∀ k, (Y k).Interior m M
  /-- The centres have no pending tokens and no retired positions. -/
  quiet : ∀ k, (Y k).Quiet
  /-- The second census belongs to the required neighbourhood. -/
  near : ∀ k, s.Near (Y k) (X k)

namespace Nearby

variable (h : Nearby s m M N Y X)
include h

-- Positive population in the tail of the filter.
theorem pop : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), 0 < (N k:ℝ) := by
  filter_upwards [h.grows.eventually (eventually_gt_atTop 0)] with k hk
  exact_mod_cast hk

-- Along nearby sequences, a linearly bounded statistic and one differing by at most a multiple
-- of separation plus one have aligned normalisations.
theorem linear {a b : ℕ → ℝ} {B C : ℝ} (ha : ∀ k, |a k| ≤ B * N k)
    (hb : ∀ k, |b k - a k| ≤ C * ((Y k).separation (X k)) + 1) :
    Aligned (fun k => b k / N k) (fun k => a k / N k) := by
  obtain ⟨z,_,hz⟩ := compact_limit (a := -B) (b := B) (fun k => a k / N k) (by
    filter_upwards [h.pop] with k hk
    rw [Set.mem_Icc,← abs_le,abs_div,abs_of_pos hk,div_le_iff₀ hk]; exact ha k)
  refine ⟨z,transport_limit hz ?_,hz⟩
  intro ε hε
  have ht := (small_separation h.grows h.near).const_mul C
  have ht₁ : Tendsto (fun k => 1 / (N k:ℝ)) (hyperfilter ℕ : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp h.grows)
  filter_upwards [h.pop,(tendsto_order.mp (ht.add ht₁)).2 ε (by simpa using hε)] with k hk he
  rw [div_sub_div_same,abs_div,abs_of_pos hk]
  rw [← mul_div_assoc, ← add_div] at he
  exact (div_le_div_of_nonneg_right (hb k) hk.le).trans he.le

-- Alignment of normalised scores along nearby sequences for uniformly quadratically bounded
-- tests.
theorem score {f : ℕ → TestFn} {B : ℝ} (hB : 0 < B)
    (hf : ∀ k i j, |f k i j| ≤ B * ((i : ℝ) + j) ^ 2) :
    Aligned (fun k => (X k).score (f k)/N k) (fun k => (Y k).score (f k)/N k) := by
  have hM := h.bound
  have hb (k) : |(Y k).score (f k)| ≤ B * (M*N k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.core k).moment hB.le)
    unfold Census.score
    rw [mul_sum]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun v _ => ?_)
    apply le_trans (hf k _ _)
    apply mul_le_mul_of_nonneg_left _ hB.le
    generalize (Y k).d v true = i
    generalize (Y k).d v false = j
    rcases Nat.eq_zero_or_pos (i+j) with hh|hh
    · simp [show i = 0 by omega,show j = 0 by omega]
    · exact pow_le_pow_right₀ (by exact_mod_cast hh) (by decide)
  obtain ⟨z,_,hz⟩ := compact_limit (a := -(B*M)) (b := B*M) (fun k => (Y k).score (f k) / N k) (by
    filter_upwards [h.pop] with k hk
    rw [Set.mem_Icc,← abs_le,abs_div,abs_of_pos hk,div_le_iff₀ hk,mul_assoc]; exact hb k)
  refine ⟨z,transport_limit hz ?_,hz⟩
  intro ε hε
  let K := 1 + 4*B*M/ε
  have hK : 1 ≤ K := by unfold K; exact le_add_of_nonneg_right (by positivity)
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have htail : 2*B/K*M ≤ ε/2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK']
    unfold K; field_simp; linarith
  have ht := (small_separation h.grows h.near).const_mul (2*B*K^2)
  filter_upwards [h.pop, (tendsto_order.mp ht).2 (ε / 2) (by simpa using half_pos hε)] with k hk he
  rw [div_sub_div_same,abs_div,abs_of_pos hk,div_le_iff₀ hk]
  have hd := (h.near k).1.quadratic_diff hB.le (hf k) hK
  have hl := mul_le_mul_of_nonneg_left ((h.near k).bounds (h.quiet k)).1
    (show 0 ≤ 2*B*K^2 by positivity)
  rw [← mul_div_assoc,div_lt_iff₀ hk] at he
  linarith only [hd,hl,he,
    mul_le_mul_of_nonneg_left (h.core k).moment (show 0 ≤ 2*B/K by positivity),
    mul_le_mul_of_nonneg_right htail hk.le]

end Nearby

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census
