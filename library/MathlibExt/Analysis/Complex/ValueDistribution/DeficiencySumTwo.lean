/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.DeficiencySum

import Mathlib.Tactic.Linarith

/-!
# Meromorphic functions with deficiency sum two (Hayman–Lingham Problem 1.3)

W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Problem 1.3: if `f(z)` is
meromorphic of finite order `ρ` and `∑ δ(a, f) = 2`, it is conjectured that `ρ = n/2` with `n` an
integer, `n ≥ 2`, and that all the deficiencies are rational (F. Nevanlinna).
-/

@[expose] public section

namespace MathlibExt.Analysis.DeficiencySumTwoNevanlinnaAMR22Problem1003Wanted

/-!
Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200, Problem 1.3 (conjecture of F. Nevanlinna). UnsolvedMath record
UM-02301003 (`AMR-022-1003`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Nevanlinna theory uses Mathlib's `ValueDistribution`: `T(r, f) = characteristic f ⊤ r = m(r, ∞) +
N(r, ∞)` and `m(r, a) = proximity f a r` for `a ∈ ℂ ∪ {∞}` (`WithTop ℂ`). The deficiency is `δ(a, f)
= liminf_{r → ∞} m(r, a)/T(r, f)` and the order `ρ = limsup log T(r, f) / log r` (in `EReal`). `f`
is meromorphic on `ℂ` and not constant (off a codiscrete set), and the deficiency sum over `ℂ ∪ {∞}`
is taken in `ℝ≥0∞`. Both conclusions are stated in one target.
-/

/-- The Nevanlinna characteristic `T(r, f) = m(r, ∞) + N(r, ∞)`. -/
noncomputable def nevanlinnaT (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ValueDistribution.characteristic f ⊤ r

/-- The Nevanlinna deficiency `δ(a, f) = liminf_{r → ∞} m(r, a) / T(r, f)` of `a ∈ ℂ ∪ {∞}`,
with the quotient computed in `ℝ` (`x / 0 = 0`) and the real `liminf`; a real-valued `liminf`
cannot represent an infinite lower limit. For `f` meromorphic and not equal to a constant off a
set without accumulation points, `T(r, f) → ∞` and `0 ≤ m(r, a) ≤ T(r, f) + O(1)`, so this is the
classical deficiency, in `[0, 1]`; for `f` equal to a constant off such a set (for instance
`f = 0`) the value is fixed by these conventions. -/
noncomputable def deficiency (f : ℂ → ℂ) (a : WithTop ℂ) : ℝ :=
  Filter.liminf (fun r : ℝ => ValueDistribution.proximity f a r / nevanlinnaT f r) Filter.atTop

/-- The order `ρ = limsup_{r → ∞} log T(r, f) / log r` of `f`, in `EReal` (so it may be `⊤`),
with the quotient computed in `ℝ` (`log 0 = 0`, `x / 0 = 0`). For `f` meromorphic and not equal
to a constant off a set without accumulation points, `T(r, f) → ∞`, so these conventions affect
only bounded `r` and this is the classical order; for `f` equal to a constant off such a set the
value is fixed by the conventions. -/
noncomputable def order (f : ℂ → ℂ) : EReal :=
  Filter.limsup (fun r : ℝ => ((Real.log (nevanlinnaT f r) / Real.log r : ℝ) : EReal)) Filter.atTop

/-- F. Nevanlinna's conjecture (Hayman–Lingham Problem 1.3): if `f` is meromorphic on `ℂ`, not
constant in the sense that for no `c` does `f z = c` hold for all `z` outside a set without
accumulation points in `ℂ`, of finite order `ρ`, and `∑_a δ(a, f) = 2`, the sum running over the
whole Riemann sphere `ℂ ∪ {∞}` (`WithTop ℂ`) of the deficiencies, each replaced by
`max (δ(a, f), 0)` and summed in `ℝ≥0∞`, then `ρ = n / 2` for an integer `n ≥ 2` and every
deficiency is rational. -/
def deficiencySumTwoConjecture : Prop :=
  ∀ f : ℂ → ℂ, Meromorphic f → (¬ ∃ c : ℂ, ∀ᶠ z in Filter.codiscrete ℂ, f z = c) →
    order f < ⊤ → ∑' a : WithTop ℂ, ENNReal.ofReal (deficiency f a) = 2 →
      (∃ n : ℕ, 2 ≤ n ∧ order f = (n : EReal) / 2) ∧ ∀ a : WithTop ℂ, ∃ q : ℚ, deficiency f a = q

section deficiency

open Filter Real Set Topology ValueDistribution

variable {f : ℂ → ℂ}

-- For a non-constant meromorphic function, `f - b` has finite order at every point.
theorem meromorphicOrderAt_sub_ne_top (hf : Meromorphic f)
    (hc : ¬ ∃ c : ℂ, ∀ᶠ z in codiscrete ℂ, f z = c) (b z : ℂ) :
    meromorphicOrderAt (fun z ↦ f z - b) z ≠ ⊤ := by
  intro h
  have hfb : Meromorphic fun z ↦ f z - b := hf.sub (Meromorphic.const b)
  refine hc ⟨b, ?_⟩
  change {z | f z = b} ∈ codiscreteWithin univ
  rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
  intro w hw
  have h1 := hfb.meromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected
    isPreconnected_univ (mem_univ z) hw h
  rw [meromorphicOrderAt_eq_top_iff] at h1
  filter_upwards [h1] with y hy
  exact .inl (sub_eq_zero.1 hy)

-- The proximity functions are bounded by the characteristic function, up to a constant.
theorem exists_proximity_le (hf : Meromorphic f) (a : WithTop ℂ) : ∃ C, 0 ≤ C ∧ ∀ r, 1 ≤ r →
    0 ≤ proximity f a r ∧ proximity f a r ≤ nevanlinnaT f r + C := by
  induction a with
  | top =>
    refine ⟨0, le_rfl, fun r hr ↦ ⟨proximity_nonneg _, ?_⟩⟩
    have h1 : 0 ≤ logCounting f ⊤ r := logCounting_nonneg hr
    rw [nevanlinnaT, characteristic, Pi.add_apply]
    linarith
  | coe a =>
    obtain ⟨C, hC0, hC⟩ := exists_forall_proximity_add_le hf a
    refine ⟨C, hC0, fun r hr ↦ ⟨proximity_nonneg _, ?_⟩⟩
    obtain ⟨-, -, -, h1, -, h2⟩ := hC r hr
    rw [IsGrowthSequence.proximity_coe_eq, nevanlinnaT]
    linarith

section nonconstant

variable (hf : Meromorphic f) (hord : ∀ b z, meromorphicOrderAt (fun z ↦ f z - b) z ≠ ⊤)

include hf hord

theorem eventually_proximity_div_mem (a : WithTop ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, 0 ≤ proximity f a r / nevanlinnaT f r ∧
      proximity f a r / nevanlinnaT f r ≤ 1 + ε := by
  obtain ⟨C, hC0, hC⟩ := exists_proximity_le hf a
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_characteristic_atTop hf hord).eventually_ge_atTop (C / ε + 1)] with r hr hT
  have hT0 : 0 < nevanlinnaT f r := by
    have : 0 ≤ C / ε := by positivity
    rw [nevanlinnaT]
    linarith
  obtain ⟨h1, h2⟩ := hC r hr
  refine ⟨div_nonneg h1 hT0.le, ?_⟩
  rw [div_le_iff₀ hT0]
  have h3 : C ≤ ε * nevanlinnaT f r := by
    have h4 : C / ε ≤ nevanlinnaT f r := by
      rw [nevanlinnaT]
      linarith
    rwa [div_le_iff₀' hε] at h4
  linarith

theorem isBoundedUnder_proximity_div (a : WithTop ℂ) :
    IsBoundedUnder (· ≥ ·) atTop fun r ↦ proximity f a r / nevanlinnaT f r :=
  ⟨0, (eventually_map.2 ((eventually_proximity_div_mem hf hord a one_pos).mono fun _ h ↦ h.1))⟩

theorem isCoboundedUnder_proximity_div (a : WithTop ℂ) :
    IsCoboundedUnder (· ≥ ·) atTop fun r ↦ proximity f a r / nevanlinnaT f r := by
  refine IsBoundedUnder.isCoboundedUnder_ge ?_
  exact ⟨1 + 1, eventually_map.2 ((eventually_proximity_div_mem hf hord a one_pos).mono
    fun _ h ↦ h.2)⟩

/-- The deficiencies of a meromorphic function `f` are non-negative if no function `f - b` vanishes
identically near a point. -/
theorem deficiency_nonneg (a : WithTop ℂ) : 0 ≤ deficiency f a :=
  le_liminf_of_le (isCoboundedUnder_proximity_div hf hord a)
    ((eventually_proximity_div_mem hf hord a one_pos).mono fun _ h ↦ h.1)

/-- The deficiencies of a meromorphic function `f` are at most one if no function `f - b` vanishes
identically near a point. -/
theorem deficiency_le_one (a : WithTop ℂ) : deficiency f a ≤ 1 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine liminf_le_of_le (isBoundedUnder_proximity_div hf hord a) fun b hb ↦ ?_
  obtain ⟨r, h1, h2⟩ := (hb.and (eventually_proximity_div_mem hf hord a hε)).exists
  exact h1.trans h2.2

-- The deficiency is an asymptotic lower bound for the quotient of the proximity function and the
-- characteristic function.
theorem eventually_deficiency_sub_mul_le (a : WithTop ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, (deficiency f a - ε) * nevanlinnaT f r ≤ proximity f a r := by
  have h1 : deficiency f a - ε < deficiency f a := by linarith
  filter_upwards [eventually_lt_of_lt_liminf h1 (isBoundedUnder_proximity_div hf hord a),
    (tendsto_characteristic_atTop hf hord).eventually_ge_atTop 1] with r h2 h3
  have hT0 : 0 < nevanlinnaT f r := by
    rw [nevanlinnaT]
    linarith
  exact ((lt_div_iff₀ hT0).1 h2).le

/-- The order of a meromorphic function `f` is non-negative if no function `f - b` vanishes
identically near a point. -/
theorem order_nonneg : 0 ≤ order f := by
  have h1 : ∀ᶠ r in atTop, (0 : EReal) ≤ ((log (nevanlinnaT f r) / log r : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_characteristic_atTop hf hord).eventually_ge_atTop 1] with r h2 h3
    exact EReal.coe_nonneg.2 (div_nonneg (log_nonneg h3) (log_nonneg h2))
  exact (le_liminf_of_le (by isBoundedDefault) h1).trans liminf_le_limsup

end nonconstant

-- Upper bounds for the characteristic function in terms of the order.
theorem eventually_log_le_of_order_eq {ρ : ℝ} (hρ : order f = ρ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in atTop, log (characteristic f ⊤ (exp s)) ≤ (ρ + η) * s := by
  have h1 : order f < ((ρ + η : ℝ) : EReal) := by
    rw [hρ]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  filter_upwards [tendsto_exp_atTop.eventually (eventually_lt_of_limsup_lt h1),
    eventually_gt_atTop 0] with s h2 h3
  have h4 := EReal.coe_lt_coe_iff.1 h2
  rw [log_exp, div_lt_iff₀ h3] at h4
  exact h4.le

-- Lower bounds for the characteristic function in terms of the order.
theorem frequently_le_log_of_order_eq {ρ : ℝ} (hρ : order f = ρ) {η : ℝ} (hη : 0 < η) :
    ∃ᶠ s in atTop, (ρ - η) * s ≤ log (characteristic f ⊤ (exp s)) := by
  have h1 : ((ρ - η : ℝ) : EReal) < order f := by
    rw [hρ]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  have h2 := frequently_lt_of_lt_limsup (by isBoundedDefault) h1
  rw [← map_exp_atTop, frequently_map] at h2
  refine (h2.and_eventually (eventually_gt_atTop 0)).mono fun s hs ↦ ?_
  have h4 := EReal.coe_lt_coe_iff.1 hs.1
  rw [log_exp, lt_div_iff₀ hs.2] at h4
  exact h4.le

end deficiency

/--
Resolved true: Drasin proved F. Nevanlinna's conjecture: a meromorphic function of finite order `ρ`
with deficiency sum `2` has `2ρ` an integer `≥ 2`, and each of its deficiencies is a positive
integer multiple of `1/ρ` or `0`, hence rational (Hayman–Lingham Update 1.3). Source: W. K. Hayman
and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary Edition (2019),
arXiv:1809.07200, Problem 1.3 (conjecture of F. Nevanlinna); resolution: D. Drasin, Proof of a
conjecture of F. Nevanlinna concerning functions which have deficiency sum two, Acta Math. 158
(1987), 1-94; recorded in Hayman–Lingham, Update 1.3, Section 1.1, THEOREM: "F. Nevanlinna's
conjecture is correct": if f is meromorphic in the plane of finite order λ = limsup log T(r)/log r
and ∑ δ(a) = 2, then 2λ is an integer ≥ 2 (1.4) and every deficient value has δ(a) = λ⁻¹ p(a) with
p(a) a positive integer (1.5); Hayman–Lingham Update 1.3: "The conjecture was completely proved by
Drasin", https://doi.org/10.1007/BF02392256.
-/
theorem deficiencySumTwoConjecture_holds : deficiencySumTwoConjecture := by
  intro f hf hc hfin hsum
  have hord := meromorphicOrderAt_sub_ne_top hf hc
  -- the order is a non-negative real number
  have h0 := order_nonneg hf hord
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, order f = ρ :=
    ⟨(order f).toReal, (EReal.coe_toReal hfin.ne (ne_bot_of_le_ne_bot (by simp) h0)).symm⟩
  have hρ0 : 0 ≤ ρ := by
    rw [hρ] at h0
    exact EReal.coe_nonneg.1 h0
  have hd0 := deficiency_nonneg hf hord
  -- the set of deficient values is countable, and finite sums approximate the total
  have hcount : {a | deficiency f a ≠ 0}.Countable := by
    have h1 := Summable.countable_support_ennreal
      (f := fun a : WithTop ℂ ↦ ENNReal.ofReal (deficiency f a)) (by rw [hsum]; simp)
    refine h1.mono fun a ha ↦ ?_
    rw [Function.mem_support, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact lt_of_le_of_ne (hd0 a) (Ne.symm ha)
  have hsum' : ∀ ε > 0, ∃ A : Finset (WithTop ℂ), 2 - ε ≤ ∑ a ∈ A, deficiency f a := by
    intro ε hε
    have h1 : ENNReal.ofReal (2 - ε) < ⨆ A : Finset (WithTop ℂ),
        ∑ a ∈ A, ENNReal.ofReal (deficiency f a) := by
      rw [← tsum_eq_iSup_sum, hsum, ← ENNReal.ofReal_ofNat 2]
      exact (ENNReal.ofReal_lt_ofReal_iff two_pos).2 (by linarith)
    obtain ⟨A, hA⟩ := lt_iSup_iff.1 h1
    refine ⟨A, ?_⟩
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hd0 a] at hA
    by_contra! h2
    exact absurd (ENNReal.ofReal_le_ofReal h2.le) (not_le.2 hA)
  obtain ⟨n, hn2, hnρ, hk⟩ := ValueDistribution.exists_nat_two_mul_eq_of_deficiency hf hord hρ0
    (fun η hη ↦ eventually_log_le_of_order_eq hρ hη)
    (fun η hη ↦ frequently_le_log_of_order_eq hρ hη)
    hd0 (deficiency_le_one hf hord)
    (fun a ε hε ↦ eventually_deficiency_sub_mul_le hf hord a hε) hcount hsum'
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    exact_mod_cast this.ne'
  refine ⟨⟨n, hn2, ?_⟩, fun a ↦ ?_⟩
  · have h1 : ρ = n / 2 := by linarith
    rw [hρ, h1, EReal.coe_div]
    rfl
  · obtain ⟨k, hk⟩ := hk a
    refine ⟨2 * k / n, ?_⟩
    push_cast
    rw [eq_div_iff hn0, mul_comm]
    exact hk

end MathlibExt.Analysis.DeficiencySumTwoNevanlinnaAMR22Problem1003Wanted
