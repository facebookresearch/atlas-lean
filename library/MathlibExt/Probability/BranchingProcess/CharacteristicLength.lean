/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The characteristic scale of an exponentially growing population

The inverse below uses an inequality, not equality: a lifetime tail may have jumps.
The linear growth proof uses only the unit-shift limit, by telescoping logarithms on integers.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AgeDependentBranching

/-- A strict survival function `S` has shift exponent `β` when `β ≥ 0`, `S(t) > 0` for
nonnegative `t`, and `S(t+a)/S(t) → exp(-βa)` for each fixed nonnegative shift `a`.
Positivity spells out the domain of the conditional tail probabilities.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.8). -/
def HasShiftExponent (S : ℝ → ℝ) (β : ℝ) : Prop :=
  0 ≤ β ∧ (∀ t, 0 ≤ t → 0 < S t) ∧ ∀ a, 0 ≤ a →
    Tendsto (fun t ↦ S (t + a) / S t) atTop (𝓝 (Real.exp (-β * a)))

/-- For a tail function `S`, rate `α`, and observation time `t`, the characteristic length is
`inf {x > 0 : exp(-αx) S(x) ≤ exp(-αt)}`. The real infimum is totalized; for a probability
tail and `t > 0`, the set is nonempty (it contains `t`) and bounded below by zero.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.9). -/
noncomputable def characteristicLength (S : ℝ → ℝ) (α t : ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ Real.exp (-α * x) * S x ≤ Real.exp (-α * t)}

private lemma crossing_iff {S : ℝ → ℝ} {α t x : ℝ} (h : 0 < S x) :
    Real.exp (-α * x) * S x ≤ Real.exp (-α * t) ↔ α * t ≤ α * x - Real.log (S x) := by
  conv_lhs => lhs; rhs; rw [← Real.exp_log h]
  rw [← Real.exp_add, Real.exp_le_exp]
  constructor <;> intro hx <;> linarith

/-- For an exactly exponential tail on positive arguments with rate `β ≥ 0`, positive growth
rate `α`, and positive time `t`, the characteristic length is exactly `αt/(α+β)`.
The conclusion does not require an offspring law.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.9) and Remark 2.3;
exact identity derived here. -/
theorem characteristicLength_exponential {S : ℝ → ℝ} {α β t : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (ht : 0 < t) (hS : ∀ x, 0 < x → S x = Real.exp (-β * x)) :
    characteristicLength S α t = α * t / (α + β) := by
  have hd : 0 < α + β := by linarith
  have hiff (x : ℝ) (hx : 0 < x) :
      Real.exp (-α * x) * S x ≤ Real.exp (-α * t) ↔ α * t / (α + β) ≤ x := by
    rw [hS x hx, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hd]
    constructor <;> intro h <;> linarith
  apply IsLeast.csInf_eq
  refine ⟨⟨div_pos (mul_pos hα ht) hd, (hiff _ (div_pos (mul_pos hα ht) hd)).mpr le_rfl⟩, ?_⟩
  intro x hx
  exact (hiff x hx.1).mp hx.2

private lemma log_weight_nat {S : ℝ → ℝ} {α β : ℝ} (hS : HasShiftExponent S β)
    (hzero : S 0 = 1) :
    Tendsto (fun n : ℕ ↦ (α * n - Real.log (S n)) / n) atTop (𝓝 (α + β)) := by
  let w (n : ℕ) := α * n - Real.log (S n)
  have hr := (hS.2.2 1 zero_le_one).comp tendsto_natCast_atTop_atTop
  have hl := (Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp hr
  have hd : Tendsto (fun n : ℕ ↦ w (n + 1) - w n) atTop (𝓝 (α + β)) := by
    convert (tendsto_const_nhds (x := α)).sub hl using 1
    · funext n
      have hn : 0 < S (n : ℝ) := hS.2.1 _ (Nat.cast_nonneg n)
      have hn' : 0 < S ((n : ℝ) + 1) := hS.2.1 _ (by positivity)
      simp only [w, Function.comp_apply, Nat.cast_add, Nat.cast_one, Real.log_div hn'.ne' hn.ne']
      ring
    · simp
  apply hd.cesaro.congr
  intro n
  rw [Finset.sum_range_sub w n]
  simp [w, hzero, div_eq_inv_mul]

/-- For a nonincreasing tail `S` with `S(0) = 1`, positive tail on `[0,∞)`, shift exponent
`β ≥ 0` and growth rate `α > 0`, the characteristic length satisfies `ℓ(t)/t → α/(α+β)`.
No independence, lifetime density or differentiability assumption is needed.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, Lemma 2.2 and (1.10). -/
theorem tendsto_characteristicLength_div {S : ℝ → ℝ} {α β : ℝ} (hα : 0 < α)
    (hmono : Antitone S) (hzero : S 0 = 1) (hS : HasShiftExponent S β) :
    Tendsto (fun t ↦ characteristicLength S α t / t) atTop (𝓝 (α / (α + β))) := by
  let w (x : ℝ) := α * x - Real.log (S x)
  have hd : 0 < α + β := add_pos_of_pos_of_nonneg hα hS.1
  have hwm : MonotoneOn w (Ici 0) := by
    intro x _ y hy hxy
    exact sub_le_sub (mul_le_mul_of_nonneg_left hxy hα.le)
      (Real.log_le_log (hS.2.1 _ hy) (hmono hxy))
  have hgrid (r : ℝ) (hr : 0 < r) :
      Tendsto (fun t : ℝ ↦ w ⌊r * t⌋₊ / t) atTop (𝓝 ((α + β) * r)) := by
    have hn : Tendsto (fun t : ℝ ↦ ⌊r * t⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hr)
    have h := ((log_weight_nat (α := α) hS hzero).comp hn).mul
      (tendsto_nat_floor_mul_div_atTop hr.le)
    apply h.congr'
    filter_upwards [hn.eventually_gt_atTop 0] with t ht
    change w ⌊r * t⌋₊ / (⌊r * t⌋₊ : ℝ) * ((⌊r * t⌋₊ : ℝ) / t) = _
    exact div_mul_div_cancel₀ (by exact_mod_cast ht.ne')
  have hmem (t : ℝ) (ht : 0 < t) : Real.exp (-α * t) * S t ≤ Real.exp (-α * t) :=
    mul_le_of_le_one_right (Real.exp_pos _).le ((hmono ht.le).trans_eq hzero)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r, hr₁, hr₂⟩ := exists_between (max_lt ha (div_pos hα hd))
    have hr := lt_of_le_of_lt (le_max_right a 0) hr₁
    have hlt : (α + β) * r < α := by simpa [mul_comm] using (lt_div_iff₀ hd).mp hr₂
    filter_upwards [(hgrid r hr).eventually_lt_const hlt,
      (tendsto_nat_floor_mul_div_atTop hr.le).eventually_const_lt
        (lt_of_le_of_lt (le_max_left a 0) hr₁), eventually_gt_atTop (0 : ℝ)] with t hwt hat ht
    apply lt_of_lt_of_le hat (div_le_div_of_nonneg_right _ ht.le)
    apply le_csInf (s := {x : ℝ | 0 < x ∧ Real.exp (-α * x) * S x ≤ Real.exp (-α * t)})
      ⟨t, ht, hmem t ht⟩
    intro x hx
    by_contra! hltx
    have hw := hwm hx.1.le (Nat.cast_nonneg _) hltx.le
    have he := (crossing_iff (hS.2.1 x hx.1.le)).mp hx.2
    exact (not_le_of_gt ((div_lt_iff₀ ht).mp hwt)) (he.trans hw)
  · intro b hb
    obtain ⟨r, hr₁, hr₂⟩ := exists_between hb
    have hr := (div_pos hα hd).trans hr₁
    have hgt : α < (α + β) * r := by simpa [mul_comm] using (div_lt_iff₀ hd).mp hr₁
    have hn := tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hr)
    filter_upwards [(hgrid r hr).eventually_const_lt hgt,
      (tendsto_nat_floor_mul_div_atTop hr.le).eventually_lt_const hr₂,
      hn.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℝ)] with t hwt hbt hn' ht
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right _ ht.le) hbt
    apply csInf_le (show BddBelow {x : ℝ | 0 < x ∧ _} from ⟨0, fun _ hx ↦ hx.1.le⟩)
    have hz : (0 : ℝ) < ⌊r * t⌋₊ := by exact_mod_cast hn'
    exact ⟨hz, (crossing_iff (hS.2.1 _ hz.le)).mpr ((lt_div_iff₀ ht).mp hwt).le⟩

private lemma weighted_shift {S : ℝ → ℝ} {α β : ℝ} (hS : HasShiftExponent S β)
    {a : ℝ} (ha : 0 < a) :
    let F := fun x ↦ Real.exp (-α * x) * S x
    Tendsto (fun x ↦ F (x + a) / F x) atTop (𝓝 (Real.exp (-(α + β) * a))) := by
  have h := (hS.2.2 a ha.le).const_mul (Real.exp (-α * a))
  rw [← Real.exp_add, show -α * a + -β * a = -(α + β) * a by ring] at h
  apply h.congr
  intro x
  dsimp
  rw [mul_add, Real.exp_add]
  field_simp [Real.exp_ne_zero]

/-- For `α > 0` and a nonincreasing tail `S` equal to one at zero, positive at nonnegative
arguments, with all shift ratios `S(t+a)/S(t) → exp(-βa)` for `a ≥ 0` and `β ≥ 0`, the
characteristic length balances exponential growth and survival: `exp(α(t−ℓ(t))) S(ℓ(t)) → 1`.
This is a limiting balance even if the tail jumps at the threshold.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, Lemma 2.1. -/
theorem tendsto_characteristicLength_balance {S : ℝ → ℝ} {α β : ℝ} (hα : 0 < α)
    (hmono : Antitone S) (hzero : S 0 = 1) (hS : HasShiftExponent S β) :
    Tendsto (fun t ↦ Real.exp (α * (t - characteristicLength S α t)) *
      S (characteristicLength S α t)) atTop (𝓝 1) := by
  let L := characteristicLength S α
  let F (x : ℝ) := Real.exp (-α * x) * S x
  have hL : Tendsto L atTop atTop := by
    have h := (tendsto_characteristicLength_div hα hmono hzero hS).pos_mul_atTop
      (div_pos hα (add_pos_of_pos_of_nonneg hα hS.1)) tendsto_id
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using div_mul_cancel₀ _ ht.ne'
  have hF {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : F y ≤ F x :=
    mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr hα.le)))
      (hmono hxy) (hS.2.1 _ (hx.trans hxy)).le (Real.exp_pos _).le
  have posF {x : ℝ} (hx : 0 ≤ x) : 0 < F x := mul_pos (Real.exp_pos _) (hS.2.1 _ hx)
  have ratio (t : ℝ) : Real.exp (α * (t - L t)) * S (L t) = F (L t) / Real.exp (-α * t) := by
    rw [show α * (t - L t) = -α * L t - (-α * t) by ring, Real.exp_sub]
    simp only [F, div_mul_eq_mul_div]
  simp_rw [show characteristicLength S α = L from rfl, ratio]
  have near (b c : ℝ) (hb : b < 1) (hc : 1 < c) :
      ∃ a : ℝ, 0 < a ∧ b < Real.exp (-(α + β) * a) ∧ (Real.exp (-(α + β) * a))⁻¹ < c := by
    have hn : Tendsto (fun a : ℝ ↦ Real.exp (-(α + β) * a)) (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous (fun a : ℝ ↦ Real.exp (-(α + β) * a)) := by fun_prop
      simpa only [mul_zero, Real.exp_zero] using
        (hcont.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hi := hn.inv₀ one_ne_zero
    rw [inv_one] at hi
    have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
    exact (hp.and ((hn.eventually_const_lt hb).and (hi.eventually_lt_const hc))).exists
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨a, ha, hba, _⟩ := near b 2 hb one_lt_two
    have hsub : Tendsto (fun t ↦ L t - a) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-a) hL
    have h := ((weighted_shift (α := α) hS ha).comp hsub).eventually_const_lt hba
    filter_upwards [h, hL.eventually_gt_atTop a] with t ht hta
    change b < F (L t - a + a) / F (L t - a) at ht
    rw [sub_add_cancel] at ht
    have hsmall : Real.exp (-α * t) < F (L t - a) := by
      by_contra! hle
      have hle' : L t ≤ L t - a := csInf_le
        (show BddBelow {x : ℝ | 0 < x ∧ F x ≤ Real.exp (-α * t)} from ⟨0, fun _ hx ↦ hx.1.le⟩)
        ⟨sub_pos.mpr hta, hle⟩
      linarith
    exact ht.trans_le (div_le_div_of_nonneg_left (posF (ha.trans hta).le).le
      (Real.exp_pos _) hsmall.le)
  · intro c hc
    obtain ⟨a, ha, _, hac⟩ := near 0 c zero_lt_one hc
    have hi := ((weighted_shift (α := α) hS ha).comp hL).inv₀ (Real.exp_pos _).ne'
    have h := hi.eventually_lt_const hac
    filter_upwards [h, hL.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℝ)] with t ht hlt ht0
    change (F (L t + a) / F (L t))⁻¹ < c at ht
    rw [inv_div] at ht
    have hn : {x : ℝ | 0 < x ∧ F x ≤ Real.exp (-α * t)}.Nonempty :=
      ⟨t, ht0, mul_le_of_le_one_right (Real.exp_pos _).le ((hmono ht0.le).trans_eq hzero)⟩
    obtain ⟨x, hx, hxa⟩ := exists_lt_of_csInf_lt hn (show L t < L t + a by linarith)
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left (posF hlt.le).le
      (posF (add_pos hlt ha).le) ((hF hx.1.le hxa.le).trans hx.2)) ht

end AgeDependentBranching
