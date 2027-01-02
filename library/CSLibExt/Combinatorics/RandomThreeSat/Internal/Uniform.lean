/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Stable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Uniform validity of the episode estimates in the interior
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census

noncomputable section

open Filter Topology Occupancy Finset

variable {N : ℕ → ℕ} {Y X : ∀ k, Census (N k)} {s : Scale} {M m : ℝ}

/-- A valid scale with extra inequalities for pool size, moments and branching slack. -/
structure Scale.Adequate (s : Scale) (m M : ℝ) : Prop extends s.Valid where
  /-- The uniform lower bound is positive. -/
  lower : 0 < m
  /-- The upper moment bound is positive. -/
  upper : 0 < M
  /-- Choose `C` large enough that `C*(m/2) ≥ 1`. -/
  pool : 1 ≤ s.C * (m/2)
  /-- Choose `D` so that `D*(m/2)` covers the moment bound `M`. -/
  moments : M ≤ s.D * (m/2)
  /-- The coefficient of the negative queue pays for the other queues. -/
  gap : 3 + 13*s.D ≤ s.A*m

namespace Nearby

variable (h : Nearby s m M N Y X)
include h

-- Along nearby sequences both pools eventually have size at least `m/2` times the population.
private theorem large :
    ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), m/2 * N k ≤ (X k).mass ∧
      m/2 * N k ≤ (X k).trigger.supply := by
  have ht (f : ℕ → ℝ) (hf : Aligned f (fun k => ((Y k).mass:ℝ)/N k)) :
      ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), m/2 ≤ f k := by
    obtain ⟨z,hf,hz⟩ := hf
    have he : m ≤ z := ge_of_tendsto hz (by
      filter_upwards [h.pop] with k hk
      exact (le_div_iff₀ hk).mpr (h.core k).lower)
    have hm := h.pos
    exact ((tendsto_order.mp hf).1 (m/2) (by linarith)).mono fun _ hh => hh.le
  filter_upwards [h.pop,ht _ h.positions,ht _ h.available] with k hk h₁ h₂
  exact ⟨(le_div_iff₀ hk).mp h₁,(le_div_iff₀ hk).mp h₂⟩

private theorem stable_gap (hs : s.Adequate m M) :
    ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), let x := X k
      s.A * (2*(x.a:ℝ)*(x.score opp + x.trigger.waiting)) + (2+13*s.D)*x.denom .neg ≤
        s.A * x.denom .neg := by
  have ha := (Aligned.const 2).mul h.binary
  have hden := h.positions.mul h.available
  have hu := ((Aligned.const s.A).mul (ha.mul (h.opp_limit.add h.pending))).add
    ((Aligned.const (2+13*s.D-s.A)).mul hden)
  have hm := h.pos
  have hA : 0 ≤ s.A := by linarith [hs.neg]
  filter_upwards [h.pop,hu.le (show 0 < m^2 by positivity)] with k hk hle
  dsimp only at hle ⊢
  have h₁ := mul_le_mul_of_nonneg_left (h.core k).gap hA
  have h₂ := mul_le_mul_of_nonneg_right hs.gap (sq_nonneg ((Y k).mass:ℝ))
  have h₃ := pow_le_pow_left₀ (mul_nonneg hm.le hk.le) (h.core k).lower 2
  rw [denom]
  field_simp at hle
  linarith only [hle,h₁,h₂,h₃]

omit h in
private theorem degree_le {n : ℕ} {x y : Census n} (h : x.Below y) (k : ℕ)
    (hk : 1 ≤ k) (hk' : k ≤ 5) : x.score (fun i j => ((i:ℝ)+j)^k) ≤
      y.score (fun i j => ((i:ℝ)+j)^5) := by
  unfold Census.score
  refine sum_le_sum fun v _ => ?_
  have he : (x.d v true:ℝ)+x.d v false ≤ (y.d v true:ℝ)+y.d v false := by
    exact_mod_cast Nat.add_le_add (h.tokens v true) (h.tokens v false)
  apply le_trans (pow_le_pow_left₀ (by positivity) he k)
  rcases Nat.eq_zero_or_pos (y.d v true + y.d v false) with h₀|h₀
  · simp [show y.d v true = 0 by omega,show y.d v false = 0 by omega,show k ≠ 0 by omega]
  · exact pow_le_pow_right₀ (by exact_mod_cast h₀) hk'

-- An adequate scale eventually supplies the pool bounds along nearby sequences.
private theorem pool (hs : s.Adequate m M) : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), s.Pool (X k) := by
  have hc := hs.pos.trans_le hs.reg
  filter_upwards [h.large,h.stable_gap hs] with k hk he
  have hd : M * (N k:ℝ) ≤ s.D*(X k).trigger.supply := by
    linarith only [mul_le_mul_of_nonneg_left hk.2 hs.moment,
      mul_le_mul_of_nonneg_right hs.moments (Nat.cast_nonneg (α := ℝ) (N k))]
  have hu := (h.core k).moment.trans hd
  refine ⟨⟨hs.neg,(degree_le (h.near k).1 2 (by decide) (by decide)).trans hu,he⟩,?_,
    (degree_le (h.near k).1 5 (by decide) le_rfl).trans hu⟩
  linarith only [mul_le_mul_of_nonneg_left hk.2 hc.le,
    mul_le_mul_of_nonneg_right hs.pool (Nat.cast_nonneg (α := ℝ) (N k))]

private theorem stable_drift {F : ℕ → Toll} (hb : ∀ k, (F k).Bounded s.B)
    (he : ∀ k, (Y k).Equilibrium (F k)) (hm : ∀ k, Mixed (F k).test) (hr : 0 < s.r)
    (p : Phase) :
    ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), (X k).Enabled p → (X k).drift p (F k).eval ≤ s.r := by
  have h₁ := h.pos
  have ht := h.residual_zero hb he p
  cases p with
  | neg =>
    filter_upwards [h.pop,h.large,(tendsto_order.mp ht).2 (s.r*(m/2)^2) (by positivity)]
      with k hk hh hu hp
    simp only [↓reduceIte] at hu
    rw [div_lt_iff₀ (by positivity)] at hu
    rw [drift_eq_residual (hm k) hp,div_le_iff₀ (denom_pos (h.near k).2.1 hp),denom]
    have h₂ := mul_le_mul hh.1 hh.2 (by positivity) (Nat.cast_nonneg _)
    linarith only [hu,mul_le_mul_of_nonneg_left h₂ hr.le]
  | pos =>
    filter_upwards [h.pop,h.large,(tendsto_order.mp ht).2 (s.r*(m/2)) (by positivity)]
      with k hk hh hu hp
    simp only [reduceCtorEq,↓reduceIte] at hu
    rw [div_lt_iff₀ hk] at hu
    rw [drift_eq_residual (hm k) hp,div_le_iff₀ (denom_pos (h.near k).2.1 hp),denom]
    linarith only [hu,mul_le_mul_of_nonneg_left hh.1 hr.le]
  | dust =>
    filter_upwards [h.pop,h.large,(tendsto_order.mp ht).2 (s.r*(m/2)) (by positivity)]
      with k hk hh hu hp
    simp only [reduceCtorEq,↓reduceIte] at hu
    rw [div_lt_iff₀ hk] at hu
    rw [drift_eq_residual (hm k) hp,div_le_iff₀ (denom_pos (h.near k).2.1 hp),denom,
      ← (h.near k).2.1.1]
    linarith only [hu,mul_le_mul_of_nonneg_left hh.1 hr.le]

-- Simultaneous approximation of all the expected charges in a neighbourhood.
private theorem costs {F : ℕ → Toll} (hb : ∀ k, (F k).Bounded s.B)
    (he : ∀ k, (Y k).Equilibrium (F k)) (hm : ∀ k, Mixed (F k).test) (hr : 0 < s.r) :
    ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), ∀ p, (X k).Enabled p → (X k).drift p (F k).eval ≤ s.r := by
  filter_upwards [h.stable_drift hb he hm hr .neg,h.stable_drift hb he hm hr .pos,
    h.stable_drift hb he hm hr .dust] with k hn hp hd
  rintro (_|_|_) <;> assumption

end Nearby

-- For an adequate scale and large populations, transfer the pool and drift bounds from quiet
-- interior centres to nearby states for bounded mixed equilibrium charges.
theorem Scale.Adequate.local_bounds (hs : s.Adequate m M) :
    ∀ᶠ n : ℕ in atTop, ∀ (y x : Census n) (L : Toll), y.Interior m M → y.Quiet → s.Near y x →
      L.Bounded s.B → y.Equilibrium L → Mixed L.test →
        s.Pool x ∧ ∀ p, x.Enabled p → x.drift p L.eval ≤ s.r := by
  let P := fun (n : ℕ) (z : Sample n) => z.centre.Interior m M ∧ z.centre.Quiet ∧
    s.Near z.centre z.state ∧ z.toll.Bounded s.B ∧ z.centre.Equilibrium z.toll ∧ Mixed z.toll.test
  let Q := fun (n : ℕ) (z : Sample n) => s.Pool z.state ∧
    ∀ p, z.state.Enabled p → z.state.drift p z.toll.eval ≤ s.r
  have hu : ∀ᶠ n : ℕ in atTop, ∀ b, P n b → Q n b := by
    apply uniform_witness
    intro N z hN hz
    have hn : Nearby s m M N (fun k => (z k).centre) (fun k => (z k).state) :=
      ⟨hN,hs.lower,hs.upper,fun k => (hz k).1,fun k => (hz k).2.1,fun k => (hz k).2.2.1⟩
    exact (hn.pool hs).and (hn.costs (F := fun k => (z k).toll) (fun k => (hz k).2.2.2.1)
      (fun k => (hz k).2.2.2.2.1) (fun k => (hz k).2.2.2.2.2) hs.pos)
  filter_upwards [hu] with n hn
  exact fun y x L hi hq hnear hb he hm => hn ⟨y,x,L⟩ ⟨hi,hq,hnear,hb,he,hm⟩

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census
