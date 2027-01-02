/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Workload
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The premium for the first collision

An episode in the active part of the comparison has workload squared small compared with the
population. The unguarded premium pays for unit loss on a second collision. Before the first
collision, the same argument needs only a small coefficient: a restart can change the workload
by a bounded factor, and its cost is discounted by the probability of that first collision.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census.Local

noncomputable section

open Filter

variable {n : ℕ} {A : Local n} {x : Census n} {g : Bool}

-- For fixed `r, δ > 0` and `C`, eventually `1 ≤ w` and `r*w^4 ≤ n+C*w` imply `w² ≤ δ*n`.
private theorem eventually_small_work {r C δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℝ, 1 ≤ w → r * w^4 ≤ n + C*w → w^2 ≤ δ*n := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop ((2/r + C^2) / 2)),
    hlim.eventually (eventually_ge_atTop (4/(r*δ^2)))] with n hn hn'
  intro w _ hw
  have h₁ : C*w ≤ C^2/2 + w^2/2 := by nlinarith [sq_nonneg (C-w)]
  have h₂ : w^2 ≤ r/2*w^4 + 1/r := by
    rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ hr]
    nlinarith [sq_nonneg (r*w^2-1)]
  have h₃ : r*w^4 ≤ 4*n := by linarith [show 0 < 1/r by positivity,show (2:ℝ)/r = 2*(1/r) by ring]
  rw [div_le_iff₀ (by positivity)] at hn'
  have h₄ := mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α := ℝ) n)
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hr
  linarith only [h₃,h₄]

-- Fourth-power estimate from a price below one and a linear lower bound.
private theorem active_work (hn : 0 < (n : ℝ)) (hle : A.small ≤ A.large)
    (hl : -(A.large * A.work x) ≤ A.linear x) (hv : A.raw g x < 1) :
    A.small * A.work x ^ 4 ≤ n + A.large * A.work x := by
  have hr : A.small ≤ A.rate g x := by
    unfold rate
    split
    · exact le_rfl
    · exact hle
  rw [raw,div_lt_iff₀ hn] at hv
  linarith only [hl,hv,mul_le_mul_of_nonneg_right hr (show 0 ≤ A.work x ^ 4 by positivity)]

-- Bound the scaled negative hazard using a queue bound and a lower bound on the partner pool.
private theorem hazard_bound {C w : ℝ} (h : x.Regular) (hn : 0 < x.q false)
    (hp : 0 < (n : ℝ)) (hw : (x.waiting : ℝ) ≤ w) (hs : (n : ℝ) ≤ C * x.trigger.supply) :
    x.hazard .neg * n ≤ C*w := by
  have hpos := denom_pos h (p := .neg) hn
  change 0 < (x.mass : ℝ) * x.trigger.supply at hpos
  have h₁ := pos_of_mul_pos_left hpos (Nat.cast_nonneg _)
  have h₂ := pos_of_mul_pos_right hpos (Nat.cast_nonneg _)
  have hC := pos_of_mul_pos_left (hp.trans_le hs) h₂.le
  have hm : 2 * (x.a : ℝ) ≤ x.mass := by
    simp only [mass,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) x.b,Nat.cast_nonneg (α := ℝ) x.trash]
  have hq : (x.trigger.waiting : ℝ) ≤ w := by
    refine le_trans ?_ hw
    norm_cast
    simp only [waiting,trigger,↓reduceIte,Bool.false_eq_true,Nat.sub_zero]; omega
  rw [hazard,clash,denom,div_mul_eq_mul_div,div_le_iff₀ hpos]
  calc
    _ ≤ (x.mass : ℝ)*w*(C*x.trigger.supply) :=
      mul_le_mul (mul_le_mul hm hq (Nat.cast_nonneg _) h₁.le) hs hp.le
        (mul_nonneg h₁.le ((Nat.cast_nonneg _).trans hw))
    _ = _ := by ring

-- Estimate the guarded repair charge using the small-work and restart bounds.
private theorem first_charge {n w r C z L L' w' r' : ℝ} (hn : 0 < n) (hw : 1 ≤ w) (hr : 0 < r)
    (hC : 0 < C) (hz : 0 ≤ z) (hp : z * n ≤ C * w) (hs : C * (C + C ^ 5) * w ^ 2 ≤ r * n)
    (hl : L' - L ≤ C * w) (hw' : 0 ≤ w') (hR : w' ≤ C * w) (hc : r' ≤ C) :
    z * (n * ((L' + r' * w'^4) / n - (L + r * w^4) / n)) ≤ 2*r*w^3 := by
  have hw₀ : 0 ≤ w := by linarith
  have h₁ : r'*w'^4 ≤ C*(C*w)^4 :=
    mul_le_mul hc (pow_le_pow_left₀ hw' hR 4) (by positivity) hC.le
  have h₂ : n * ((L' + r' * w'^4) / n - (L + r * w^4) / n) ≤ (C+C^5)*w^4 := by
    rw [mul_sub,mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hn.ne']
    have hw₁ := pow_le_pow_right₀ hw (show 1 ≤ (4:ℕ) by decide)
    linarith only [h₁,hl,mul_le_mul_of_nonneg_left hw₁ hC.le,show 0 ≤ r*w^4 by positivity]
  apply le_of_mul_le_mul_left _ hn
  calc
    _ = z*n*(n*((L'+r'*w'^4)/n-(L+r*w^4)/n)) := by ring
    _ ≤ z*n*((C+C^5)*w^4) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ C*w*((C+C^5)*w^4) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ w^3 by positivity),
        show 0 ≤ r*n*w^3 by positivity]

-- Bound the unguarded charge for unit loss using the hazard and affine lower bounds.
private theorem second_charge {n w C z L : ℝ} (hn : 0 < n) (hw : 1 ≤ w) (hC : 0 < C)
    (hz : 0 ≤ z) (hp : z * n ≤ C * w) (hl : -(C * w) ≤ L) :
    z * (n * (1 - (L + C * w^4) / n)) ≤ 2*C*w^3 := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (show 1 ≤ (4:ℕ) by decide)) hC.le
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (show 1 ≤ (3:ℕ) by decide)) hC.le
  have h₃ : 0 ≤ (L + C*w^4)/n := div_nonneg (by linarith) hn.le
  have hw₀ : 0 ≤ w := by linarith
  apply le_trans (b := z*n)
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hn.le (by linarith)) hz
  · linarith only [hp,h₂,show 0 ≤ C*w^3 by positivity]

/-- Conditions controlling the cost of a restart. -/
structure Restart (A : Local n) (x : Census n) : Prop where
  /-- Restarting after a collision is allowed. -/
  inside : A.domain x.trigger.restart
  /-- The waiting queue fits in the workload. -/
  waiting : (x.waiting : ℝ) ≤ A.work x
  /-- Even after removing one token the pool has linear size. -/
  supply : (n : ℝ) ≤ A.large * x.trigger.supply
  /-- The linear cost of the reset is bounded by a multiple of the workload. -/
  linear : A.linear x.trigger.restart - A.linear x ≤ A.large * A.work x
  /-- A restart changes the workload by a bounded factor. -/
  work : A.work x.trigger.restart ≤ A.large * A.work x

/-- Local hypotheses only need to be checked at states with small squared workload. -/
structure Estimates (A : Local n) (δ : ℝ) : Prop where
  /-- Strictly positive correction coefficient. -/
  pos : 0 < A.small
  /-- A larger premium may be needed after a restart. -/
  le : A.small ≤ A.large
  /-- The correction covers any negative part of the linear term. -/
  lower : ∀ x, A.domain x → -(A.large * A.work x) ≤ A.linear x
  /-- A constant shift in the workload pays for the fourth moment. -/
  shift : ∀ x, A.domain x → 1 ≤ A.work x ∧ 7*(1+A.moment) ≤ A.work x
  /-- Local drift and fourth moments only concern small workloads. -/
  moves : ∀ x p, A.domain x → x.Regular → A.work x^2 ≤ δ*n → x.Enabled p → A.Ordinary x p
  /-- The same locality suffices for a possible restart. -/
  restart : ∀ x, A.domain x → x.Regular → A.work x^2 ≤ δ*n → 0 < x.q false →
    0 < x.hazard .neg → A.Restart x

-- For fixed positive coefficients and tolerance, the local estimates imply soundness for all
-- sufficiently large populations.
theorem estimates_sound {r C δ : ℝ} (hr : 0 < r) (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Local n, A.small = r → A.large = C → A.Estimates δ → A.Sound := by
  let d := min δ (r/(C*(C+C^5)))
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [eventually_small_work (C := C) hr hd,eventually_gt_atTop (0 : ℕ)] with n hh hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  intro A h₁ h₂ he
  have localize (x) (g) (hx : A.domain x) (hv : A.raw g x < 1) :
      A.work x^2 ≤ δ*n ∧ A.large*(A.large+A.large^5)*A.work x^2 ≤ A.small*n := by
    have hw := active_work hn' he.le (he.lower _ hx) hv
    rw [h₁,h₂] at hw
    have hs := hh (A.work x) (he.shift _ hx).1 hw
    refine ⟨hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le),?_⟩
    have hm := hs.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hm
    rw [h₁,h₂,mul_comm]; exact hm
  refine ⟨hn',he.pos,he.le,he.shift,fun g x p hx h hv => he.moves _ _ hx h (localize x g hx hv).1,
    fun g x hx h hv hq hz => (he.restart x hx h (localize x g hx hv).1 hq hz).inside,?_⟩
  intro g x hx h hv hq hz
  obtain ⟨hu,hs⟩ := localize x g hx hv
  have ht := he.restart x hx h hu hq hz
  have hp := hazard_bound h hq hn' ht.waiting ht.supply
  have hw := (he.shift _ hx).1
  have hc : 0 < A.large := he.pos.trans_le he.le
  cases g with
  | false =>
    have he' := second_charge hn' hw hc hz.le hp (he.lower _ hx)
    simpa only [raw,rate,exceptional,Bool.false_eq_true,hq.ne',or_self,↓reduceIte] using he'
  | true =>
    have hw' : 0 ≤ A.work x.trigger.restart := le_trans zero_le_one (he.shift _ ht.inside).1
    have hc' : A.rate false x.trigger.restart ≤ A.large := by
      unfold rate
      split
      · exact he.le
      · exact le_rfl
    have he' := first_charge hn' hw he.pos hc hz.le hp hs ht.linear hw' ht.work hc'
    simp only [exceptional,↓reduceIte,raw,show A.rate true x = A.small by simp [rate]]
    exact he'

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census.Local
