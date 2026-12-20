/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQCompact.CappedMaximizer
public import MathlibExt.GameTheory.MechanismDesign.HullRaiseReceipt
public import MathlibExt.GameTheory.MechanismDesign.KinkCurve

@[expose] public section

/-! # Sellers and the binding price at the capped lexicographic maximizer

The family of `JQCompact.Chop`: base curves `rᵢ` continuous and concave on `[0, 1]` with
`rᵢ(0) ≥ 0`, nondecreasing on `[0, aᵢ]` and linear from `(aᵢ, rᵢ(aᵢ))` to `(1, 0)`, `0 < aᵢ < 1`
(the shape of Lemma 2), a special buyer with endpoint revenue `r₀ ≥ 0`, and parameters
`xᵢ = (cᵢ, dᵢ)`. The instance at `x` is `chopLaws x`: the value law of `(r₀ + ∑ dᵢ)(1 - q)` and the
value laws of `hullChop rᵢ aᵢ cᵢ dᵢ`. `F(p)` denotes the expected receipt of the common posted
price `p`, `∫ anonymousReceipt p ∂(Measure.pi (chopLaws x))`; (C0) is `F(p) ≤ 1` at every finite
price `p > 1`. Prices `β` below are finite; nothing is assumed or concluded about `β = ∞`. The
strict endpoint-revenue condition `(r₀ + ∑ dᵢ) + ∑ᵢ gᵢ(0) < 1` (`gᵢ = hullChop rᵢ aᵢ cᵢ dᵢ`) is a
separate hypothesis wherever it is used, not part of (C0).

* `sellers_of_isLexMax`: let `β > 1` be such that `F(p) < 1` at every price `p > β`, and let the
  endpoint revenues sum to less than `1`. Every buyer `k` whose value law accepts `β` with positive
  probability is strictly below its cap, its curve is affine `gₖ(0) + m q` on
  `[0, sellQuantile gₖ β]` with `m > 1`, and its value law has the tail form
  `Pr[v < p] = 1 - gₖ(0)/(p - m)` at every price `p > β`.
* `exists_binding_price_of_isLexMax`: if the endpoint revenues sum to less than `1` and some
  buyer is strictly below its cap, there is a finite `β > 1` with `F(β) = 1` and `F(p) < 1` at
  every price `p > β`. `F(1) < 1`; without slack the first bullet would give a feasible raise of
  the buyer below its cap (`eventually_integral_anonymousReceipt_le_one`); `β` is the supremum of
  the prices `p ≥ 1` with `F(p) ≥ 1`, attained by upper semicontinuity
  (`eventually_integral_anonymousReceipt_lt_add`) and bounded by the high-price bound
  (`exists_eventually_integral_anonymousReceipt_lt_one`). No derivative is claimed here.
* Facts used later: `mul_sellQuantile_eq_of_affine`, `valueLaw_update_cons`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, §4.3, Case I.1 and Case I.2, Definition 2.
-/

open MeasureTheory Set Filter Topology Asymptotics
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.JQCompact

variable {n : ℕ} {r : Fin n → ℝ → ℝ} {a : Fin n → ℝ} {r₀ : ℝ}

/-- A selling affine curve meets the price line at its selling quantile: for `g` continuous on
`[0, 1]` with `g(0) ≥ 0`, `g(1) = 0`, `β > 0`, `Q = sellQuantile g β > 0` and `g` affine
`g(0) + m q` on `[0, Q]`, `β Q = g(0) + m Q`. -/
theorem mul_sellQuantile_eq_of_affine {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1)) (h0 : 0 ≤ g 0)
    (h1 : g 1 = 0) {β m : ℝ} (hβ : 0 < β) (hQ0 : 0 < sellQuantile g β)
    (hm : ∀ q ∈ Icc 0 (sellQuantile g β), g q = g 0 + m * q) :
    β * sellQuantile g β = g 0 + m * sellQuantile g β := by
  set Q := sellQuantile g β
  have hQmem := sellQuantile_mem hc h0 β
  rw [← hm Q ⟨hQ0.le, le_rfl⟩]
  refine le_antisymm hQmem.2 ?_
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le hQmem.1.2 with hQ1 | hQ1
  · have hQ1' : Q = 1 := hQ1
    have h2 : β * Q = β := by rw [hQ1', mul_one]
    rw [hQ1', h1] at hlt
    linarith
  · exact absurd (mul_sellQuantile_eq hc h0 hQ1) (ne_of_lt hlt)

/-- A concave curve affine on `[0, Q]` with slope `m` has every chord slope from `0` at most `m`. -/
private lemma chord_le_slope {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g) {Q m : ℝ}
    (hQ : Q ∈ Ioc (0 : ℝ) 1) (haff : ∀ q ∈ Icc 0 Q, g q = g 0 + m * q) {u : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) 1) : (g u - g 0) / u ≤ m := by
  rcases le_total u Q with huQ | huQ
  · rw [haff u ⟨hu.1.le, huQ⟩, show g 0 + m * u - g 0 = m * u by ring, mul_div_assoc,
      div_self hu.1.ne', mul_one]
  · have hsec := hg.neg.secant_mono (a := 0) (x := Q) (y := u) ⟨le_rfl, zero_le_one⟩
      ⟨hQ.1.le, hQ.2⟩ ⟨hu.1.le, hu.2⟩ hQ.1.ne' hu.1.ne' huQ
    simp only [Pi.neg_apply, sub_zero] at hsec
    have e1 : (-g Q - -g 0) / Q = -((g Q - g 0) / Q) := by ring
    have e2 : (-g u - -g 0) / u = -((g u - g 0) / u) := by ring
    rw [e1, e2] at hsec
    have hQm : (g Q - g 0) / Q = m := by
      rw [haff Q ⟨hQ.1.le, le_rfl⟩, show g 0 + m * Q - g 0 = m * Q by ring, mul_div_assoc,
        div_self hQ.1.ne', mul_one]
    linarith

/-- **Value laws after updating one buyer of a family with a special buyer in front.** For `f :
ℝ → ℝ`, `gs : Fin n → ℝ → ℝ`, `k : Fin n` and `H : ℝ → ℝ`, the value laws of `Function.update
(Fin.cons f gs) k.succ H` are `Fin.cons (valueLaw f) (fun i => valueLaw (Function.update gs k H
i))`. -/
theorem valueLaw_update_cons (f : ℝ → ℝ) (gs : Fin n → ℝ → ℝ) (k : Fin n) (H : ℝ → ℝ) :
    (fun i => valueLaw (Function.update (Fin.cons f gs : Fin (n + 1) → ℝ → ℝ) k.succ H i)) =
      (Fin.cons (valueLaw f) (fun i => valueLaw (Function.update gs k H i)) :
        Fin (n + 1) → Measure ℝ) := by
  rw [← Fin.cons_update]
  funext j
  refine Fin.cases rfl (fun i => rfl) j

/-- **Sellers at the capped lexicographic maximizer.** Let base curves `r i` be concave and
continuous on `[0, 1]` with `r i 0 ≥ 0`, `a i ∈ (0, 1)`, monotone on `[0, a i]`, and linear `(r
i (a i)) * (1 - q) / (1 - a i)` on `[a i, 1]`, with `r₀ ≥ 0` and `IsLexMax r a r₀ x`. Assume
independent buyers with laws `chopLaws r a r₀ x`, strict endpoint sum `(r₀ + ∑ i, (x i).2) + ∑
i, g_i(0) < 1` (where `g_i = hullChop (r i) (a i) (x i).1 (x i).2`), and a finite price `β > 1`
with expected anonymous receipt `< 1` for every `p > β`. For every buyer `k` selling at `β`
(`(valueLaw g_k).real (Iio β) < 1`), `(x k).1 < r k (a k)` and there exists `m > 1` such that
`g_k(q) = g_k(0) + m * q` on `[0, sellQuantile g_k β]` and `(valueLaw g_k).real (Iio p) = 1 -
g_k(0) / (p - m)` for every `p > β`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.1 and Definition
2. -/
theorem sellers_of_isLexMax
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ r i 0) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hr₀ : 0 ≤ r₀) {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x) {β : ℝ} (hβ : 1 < β)
    (hstrict : ∀ p > β, ∫ v, anonymousReceipt p v
      ∂Measure.pi (fun j => (chopLaws r a r₀ x j : Measure ℝ)) < 1)
    (htail : (r₀ + ∑ i, (x i).2) + ∑ i, hullChop (r i) (a i) (x i).1 (x i).2 0 < 1) {k : Fin n}
    (hsell : (valueLaw (hullChop (r k) (a k) (x k).1 (x k).2)).real (Iio β) < 1) :
    (x k).1 < r k (a k) ∧ ∃ m, 1 < m ∧
      (∀ q ∈ Icc 0 (sellQuantile (hullChop (r k) (a k) (x k).1 (x k).2) β),
        hullChop (r k) (a k) (x k).1 (x k).2 q = hullChop (r k) (a k) (x k).1 (x k).2 0 + m * q) ∧
      ∀ p > β, (valueLaw (hullChop (r k) (a k) (x k).1 (x k).2)).real (Iio p) =
        1 - hullChop (r k) (a k) (x k).1 (x k).2 0 / (p - m) := by
  have hbox : ∀ i, r i 0 ≤ (x i).1 ∧ 0 ≤ (x i).2 ∧ (x i).2 ≤ (x i).1 ∧ (x i).1 ≤ r i (a i) :=
    fun i => ⟨(hmax.1.1.1 i).1, (hmax.1.1.1 i).2.1, (hmax.1.1.1 i).2.2, hmax.1.2 i⟩
  have hsh := fun i => hullChop_shape (hr i) (hc i) (h0 i) (ha i).1 (ha i).2 (hmono i) (hlin i)
    (hbox i).1 (hbox i).2.2.2 (hbox i).2.2.1
  obtain ⟨hgc, hgcont, hg0, hg0nn, hgmono, hglin⟩ := hsh k
  set g := hullChop (r k) (a k) (x k).1 (x k).2 with hgdef
  have hb : 0 ≤ r₀ + ∑ i, (x i).2 := add_nonneg hr₀ (Finset.sum_nonneg fun i _ => (hbox i).2.1)
  have hQ0 : 0 < sellQuantile g β := by
    rw [valueLaw_real_Iio hgc hgcont hg0nn] at hsell; linarith
  set Q := sellQuantile g β with hQdef
  have hQmem := sellQuantile_mem hgcont hg0nn β
  have hknot : interceptHull (r k) (x k).1 (a k) = r k (a k) :=
    interceptHull_apply_knot (hc k) (fun q hq => le_apply_knot (h0 k) (ha k).1 (ha k).2 (hmono k)
      (hlin k) hq)
      ⟨(ha k).1.le, (ha k).2.le⟩ (hbox k).2.2.2
  have hga : g (a k) = r k (a k) - (x k).2 := by
    rw [hgdef, hullChop_apply_knot _ (ha k).2, hknot]
  have hg1 : g 1 = 0 := by rw [hglin 1 ⟨(ha k).2.le, le_rfl⟩]; ring
  -- below the cap
  have hcap : (x k).1 < r k (a k) := by
    rcases lt_or_eq_of_le (hbox k).2.2.2 with h | h
    · exact h
    · exfalso
      have hga0 : g (a k) = g 0 := by rw [hga, hg0, h]
      rcases lt_or_eq_of_le (hbox k).2.2.1 with hd | hd
      · obtain ⟨u, hu, hlt⟩ := exists_lt_chord_of_lt hr hc h0 ha hmono hlin hr₀ hmax hd
        have hle : g u ≤ g 0 := by
          rw [← hga0]
          exact le_apply_knot hg0nn (ha k).1 (ha k).2 hgmono hglin ⟨hu.1.le, hu.2⟩
        have : (g u - g 0) / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hu.1.le
        linarith
      · have hg00 : g 0 = 0 := by rw [hg0, hd]; ring
        have hnull : ∀ q ∈ Icc (0 : ℝ) 1, g q = 0 := by
          intro q hq
          rcases le_total q (a k) with hqa | hqa
          · have h1 := hgmono ⟨le_rfl, (ha k).1.le⟩ ⟨hq.1, hqa⟩ hq.1
            have h2 := hgmono ⟨hq.1, hqa⟩ ⟨(ha k).1.le, le_rfl⟩ hqa
            linarith
          · rw [hglin q ⟨hqa, hq.2⟩, hga0, hg00]; ring
        have : Q ≤ 0 := by
          refine csSup_le ⟨0, zero_mem_sellSet hg0nn β⟩ fun q hq => ?_
          have := hq.2; rw [hnull q hq.1] at this
          nlinarith [hq.1.1]
        linarith
  refine ⟨hcap, ?_⟩
  have hra : g 0 < g (a k) := by rw [hg0, hga]; linarith
  by_cases haff : ∃ m, ∀ q ∈ Icc 0 Q, g q = g 0 + m * q
  · obtain ⟨m, hm⟩ := haff
    have hβQ := mul_sellQuantile_eq_of_affine hgcont hg0nn hg1 (by linarith) hQ0 hm
    have hm1 : 1 < m := by
      rcases eq_or_lt_of_le hg0nn with h0' | h0'
      · rw [← h0', zero_add] at hβQ
        have : m = β := by have := mul_right_cancel₀ hQ0.ne' hβQ.symm; linarith
        linarith
      · have hdc : (x k).2 < (x k).1 := by rw [hg0] at h0'; linarith
        obtain ⟨u, hu, hlt⟩ := exists_lt_chord_of_lt hr hc h0 ha hmono hlin hr₀ hmax hdc
        have := chord_le_slope hgc ⟨hQ0, hQmem.1.2⟩ hm hu
        linarith
    refine ⟨m, hm1, hm, fun p hp => ?_⟩
    rw [valueLaw_real_Iio hgc hgcont hg0nn,
      sellQuantile_eq_div_of_affine hgcont hg0nn rfl hQ0 hm hβQ hg0nn hp]
  · exfalso
    obtain ⟨q₀, hq₀, hint⟩ := exists_supportIntercept_gt hgc hgcont hQ0 hQmem.1.2 haff
    have hq₀1 : q₀ ∈ Ioo (0 : ℝ) 1 := ⟨hq₀.1, lt_of_lt_of_le hq₀.2 hQmem.1.2⟩
    have hβv := lt_price_of_supportIntercept_pos hgc hq₀1 hq₀.2 hQmem.1.2 hQmem.2
      (lt_of_le_of_lt hg0nn hint)
    set b := r₀ + ∑ i, (x i).2 with hbdef
    set gs : Fin n → ℝ → ℝ := fun i => hullChop (r i) (a i) (x i).1 (x i).2 with hgs
    set rr : Fin (n + 1) → ℝ → ℝ := Fin.cons (fun q => b * (1 - q)) gs with hrr
    have hrrp : ∀ j, ConcaveOn ℝ (Icc 0 1) (rr j) ∧ ContinuousOn (rr j) (Icc 0 1) ∧
        0 ≤ rr j 0 := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [hrr, Fin.cons_zero]
        exact ⟨concaveOn_mul_one_sub b, by fun_prop, by simpa using hb⟩
      · simp only [hrr, Fin.cons_succ]; exact ⟨(hsh i).1, (hsh i).2.1, (hsh i).2.2.2.1⟩
    have hlaw : (fun j => (chopLaws r a r₀ x j : Measure ℝ)) = fun j => valueLaw (rr j) := by
      funext j
      refine Fin.cases rfl (fun i => rfl) j
    have hsum : ∑ j, rr j 0 < 1 := by
      rw [Fin.sum_univ_succ]
      simp only [hrr, Fin.cons_zero, Fin.cons_succ, sub_zero, mul_one]
      exact htail
    obtain ⟨c, hcg, hcfeas, -, hHcont, -⟩ := exists_interceptHull_feasible (k := k.succ)
      (fun j => (hrrp j).1) (fun j => (hrrp j).2.1) (fun j => (hrrp j).2.2) (ha k).1 (ha k).2
      hgmono hglin hq₀1 hint hra hβ hβv
      (fun p hp => by rw [← hlaw]; exact hmax.1.1.2 p hp)
      (fun p hp => by rw [← hlaw]; exact hstrict p hp) hsum
    obtain ⟨p, hp, hlt⟩ := exists_one_lt_integral_anonymousReceipt_of_raise_of_continuousOn hr hc
      h0 ha hmono hlin hr₀ hmax hcap (c := c) hcg hHcont
    have := hcfeas p hp
    rw [valueLaw_update_cons] at this
    exact absurd this (not_le.mpr hlt)

/-- **Existence of a finite binding price at the capped lexicographic maximizer.** Let base
curves `r i` be concave and continuous on `[0, 1]` with `r i 0 ≥ 0`, `a i ∈ (0, 1)`, monotone on
`[0, a i]`, and linear `(r i (a i)) * (1 - q) / (1 - a i)` on `[a i, 1]`. Given `r₀ ≥ 0`,
`IsLexMax r a r₀ x`, strict endpoint sum `(r₀ + ∑ i, (x i).2) + ∑ i, g_i(0) < 1` (where `g_i =
hullChop (r i) (a i) (x i).1 (x i).2`), and some buyer `k` below its cap (`(x k).1 < r k (a
k)`), there exists a finite price `β > 1` where the independent-buyer expected anonymous receipt
under `chopLaws r a r₀ x` equals `1` at `β` and is strictly less than `1` for every `p > β`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.2 and Definition
2. -/
theorem exists_binding_price_of_isLexMax
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ r i 0) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hr₀ : 0 ≤ r₀) {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x)
    (htail : (r₀ + ∑ i, (x i).2) + ∑ i, hullChop (r i) (a i) (x i).1 (x i).2 0 < 1) {k : Fin n}
    (hcap : (x k).1 < r k (a k)) :
    ∃ β > 1, ∫ v, anonymousReceipt β v
        ∂Measure.pi (fun j => (chopLaws r a r₀ x j : Measure ℝ)) = 1 ∧
      ∀ p > β, ∫ v, anonymousReceipt p v
        ∂Measure.pi (fun j => (chopLaws r a r₀ x j : Measure ℝ)) < 1 := by
  have hbox : ∀ i, r i 0 ≤ (x i).1 ∧ 0 ≤ (x i).2 ∧ (x i).2 ≤ (x i).1 ∧ (x i).1 ≤ r i (a i) :=
    fun i => ⟨(hmax.1.1.1 i).1, (hmax.1.1.1 i).2.1, (hmax.1.1.1 i).2.2, hmax.1.2 i⟩
  have hsh := fun i => hullChop_shape (hr i) (hc i) (h0 i) (ha i).1 (ha i).2 (hmono i) (hlin i)
    (hbox i).1 (hbox i).2.2.2 (hbox i).2.2.1
  set b := r₀ + ∑ i, (x i).2 with hbdef
  have hb : 0 ≤ b := add_nonneg hr₀ (Finset.sum_nonneg fun i _ => (hbox i).2.1)
  set gs : Fin n → ℝ → ℝ := fun i => hullChop (r i) (a i) (x i).1 (x i).2 with hgs
  set F : Fin (n + 1) → ℝ → ℝ := Fin.cons (fun q => b * (1 - q)) gs with hF
  have hFp : ∀ j, ConcaveOn ℝ (Icc 0 1) (F j) ∧ ContinuousOn (F j) (Icc 0 1) ∧ 0 ≤ F j 0 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hF, Fin.cons_zero]
      exact ⟨concaveOn_mul_one_sub b, by fun_prop, by simpa using hb⟩
    · simp only [hF, Fin.cons_succ]; exact ⟨(hsh i).1, (hsh i).2.1, (hsh i).2.2.2.1⟩
  have hlaw : (fun j => (chopLaws r a r₀ x j : Measure ℝ)) = fun j => valueLaw (F j) := by
    funext j
    refine Fin.cases rfl (fun i => rfl) j
  rw [hlaw]
  have hsum : ∑ j, F j 0 < 1 := by
    rw [Fin.sum_univ_succ]
    simp only [hF, Fin.cons_zero, Fin.cons_succ, sub_zero, mul_one]
    exact htail
  have hfeas : ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi (fun j => valueLaw (F j)) ≤ 1 :=
    fun p hp => by rw [← hlaw]; exact hmax.1.1.2 p hp
  -- the receipt at the price `1`
  have hone : ∫ v, anonymousReceipt 1 v ∂Measure.pi (fun j => valueLaw (F j)) < 1 := by
    rw [expectedAnonymousRevenue_eq]
    have hfac : ∀ j, 0 < (valueLaw (F j)).real (Iio 1) := by
      intro j
      rw [valueLaw_real_Iio (hFp j).1 (hFp j).2.1 (hFp j).2.2]
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [hF, Fin.cons_zero]
        rw [sellQuantile_equalRevenue hb one_pos]
        have : b / (1 + b) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      · simp only [hF, Fin.cons_succ]
        have hs := sellQuantile_mem (hsh i).2.1 (hsh i).2.2.2.1 1
        have hg1 : hullChop (r i) (a i) (x i).1 (x i).2 1 = 0 := by
          rw [(hsh i).2.2.2.2.2 1 ⟨(ha i).2.le, le_rfl⟩]; ring
        have hlt : sellQuantile (hullChop (r i) (a i) (x i).1 (x i).2) 1 < 1 := by
          refine lt_of_le_of_ne hs.1.2 fun h1 => ?_
          have h := hs.2
          rw [h1, hg1] at h
          linarith
        linarith
    have : 0 < ∏ j, (valueLaw (F j)).real (Iio 1) := Finset.prod_pos fun j _ => hfac j
    linarith
  -- no uniform slack: otherwise a small raise of buyer `k` is feasible
  obtain ⟨hgc, hgcont, hg0, hg0nn, hgmono, hglin⟩ := hsh k
  set g := hullChop (r k) (a k) (x k).1 (x k).2 with hgdef
  have hknot : interceptHull (r k) (x k).1 (a k) = r k (a k) :=
    interceptHull_apply_knot (hc k) (fun q hq => le_apply_knot (h0 k) (ha k).1 (ha k).2 (hmono k)
      (hlin k) hq)
      ⟨(ha k).1.le, (ha k).2.le⟩ (hbox k).2.2.2
  have hga : g (a k) = r k (a k) - (x k).2 := by
    rw [hgdef, hullChop_apply_knot _ (ha k).2, hknot]
  have hFk : F k.succ = g := rfl
  have hslack : ∃ p ≥ 1, 1 ≤ ∫ v, anonymousReceipt p v ∂Measure.pi (fun j => valueLaw (F j)) := by
    by_contra hno
    push Not at hno
    set Δ₀ := g (a k) - g 0 with hΔ₀def
    have hΔ₀ : 0 < Δ₀ := by rw [hΔ₀def, hg0, hga]; linarith
    set good : ℝ → Prop := fun Δ => 0 < Δ ∧ Δ ≤ Δ₀
    have hgood : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), good Δ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hΔ₀)] with Δ h1 h2'
      exact ⟨h1, h2'.le⟩
    classical
    set R : ℝ → Fin (n + 1) → ℝ → ℝ := fun Δ =>
      if good Δ then Function.update F k.succ (interceptHull g (g 0 + Δ)) else F
    have hRgood : ∀ {Δ}, good Δ → R Δ = Function.update F k.succ (interceptHull g (g 0 + Δ)) :=
      fun hΔ => ite_eq_left hΔ
    have hsh' : ∀ {Δ}, good Δ → ConcaveOn ℝ (Icc 0 1) (interceptHull g (g 0 + Δ)) ∧
        ContinuousOn (interceptHull g (g 0 + Δ)) (Icc 0 1) ∧ 0 ≤ interceptHull g (g 0 + Δ) 0 :=
      fun {Δ} hΔ => by
        obtain ⟨⟨h1, h2, h3, -, -⟩, -⟩ := interceptHull_shape_of_le hgc hgcont hg0nn (ha k).1
          (ha k).2 hgmono hglin (c := g 0 + Δ) (by linarith [hΔ.1]) (by linarith [hΔ.2])
        exact ⟨h1, h2, h3⟩
    have hRp : ∀ Δ j, ConcaveOn ℝ (Icc 0 1) (R Δ j) ∧ ContinuousOn (R Δ j) (Icc 0 1) ∧
        0 ≤ R Δ j 0 := by
      intro Δ j
      by_cases hΔ : good Δ
      · rw [hRgood hΔ]
        by_cases hjk : j = k.succ
        · rw [hjk, Function.update_self]; exact hsh' hΔ
        · rw [Function.update_of_ne hjk]; exact hFp j
      · simp only [R, ite_eq_right hΔ]; exact hFp j
    have hR : ∀ j, ∀ ε > 0, ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1,
        |R Δ j q - F j q| < ε := by
      intro j ε hε
      filter_upwards [hgood, nhdsWithin_le_nhds (gt_mem_nhds hε)] with Δ hΔ hΔε q hq
      rw [hRgood hΔ]
      by_cases hjk : j = k.succ
      · rw [hjk, Function.update_self, hFk]
        have h1 := le_interceptHull (c := g 0 + Δ) hgcont hq
        have h2 := interceptHull_le_add hgc hgcont hg0nn (ha k).1 (ha k).2 hgmono hglin
          (c := g 0 + Δ) (by linarith [hΔ.1]) hq
        rw [abs_lt]; constructor <;> linarith
      · rw [Function.update_of_ne hjk, sub_self, abs_zero]; exact hε
    have hloc : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ p, 1 < p → p ≤ 1 →
        ∫ v, anonymousReceipt p v ∂Measure.pi (fun j => valueLaw (R Δ j)) ≤ 1 :=
      Filter.Eventually.of_forall fun Δ p hp hp1 => absurd hp (not_lt.mpr hp1)
    have hev := eventually_integral_anonymousReceipt_le_one (fun j => (hFp j).1)
      (fun j => (hFp j).2.1) (fun j => (hFp j).2.2) hsum one_pos hno hR
      (fun Δ j => (hRp Δ j).1) (fun Δ j => (hRp Δ j).2.2) (fun Δ j => (hRp Δ j).2.1) hloc
    obtain ⟨Δ, hΔ, hfΔ⟩ := (hgood.and hev).exists
    obtain ⟨p, hp, hlt⟩ := exists_one_lt_integral_anonymousReceipt_of_raise hr hc h0 ha hmono hlin
      hr₀ hmax hcap (c := g 0 + Δ) (by linarith [hΔ.1]) (by linarith [hΔ.2])
    have := hfΔ p hp
    rw [hRgood hΔ] at this
    have heq : (fun j => valueLaw (Function.update F k.succ (interceptHull g (g 0 + Δ)) j)) =
        (Fin.cons (valueLaw fun q => b * (1 - q))
          (fun i => valueLaw (Function.update gs k (interceptHull g (g 0 + Δ)) i)) :
          Fin (n + 1) → Measure ℝ) := valueLaw_update_cons _ _ _ _
    rw [heq] at this
    linarith
  -- the largest price with receipt at least `1`
  obtain ⟨M, -, hM⟩ := exists_eventually_integral_anonymousReceipt_lt_one (R := fun _ => F)
    (l := (⊤ : Filter ℝ)) (fun j => (hFp j).2.1) hsum
    (fun j ε hε => Filter.Eventually.of_forall fun _ q _ => by rw [sub_self, abs_zero]; exact hε)
    (fun _ j => (hFp j).1) (fun _ j => (hFp j).2.2) (fun _ j => (hFp j).2.1)
  have hMt : ∀ p ≥ M, ∫ v, anonymousReceipt p v ∂Measure.pi (fun j => valueLaw (F j)) < 1 := by
    obtain ⟨_, h⟩ := hM.exists; exact h
  set S := {p : ℝ | 1 ≤ p ∧ 1 ≤ ∫ v, anonymousReceipt p v ∂Measure.pi (fun j => valueLaw (F j))}
  obtain ⟨p₁, hp₁, hp₁1⟩ := hslack
  have hne : S.Nonempty := ⟨p₁, hp₁, hp₁1⟩
  have hbdd : BddAbove S := ⟨M, fun p hp => by
    by_contra h; push Not at h; linarith [hMt p h.le, hp.2]⟩
  set β := sSup S
  have hβ1 : 1 ≤ β := hp₁.trans (le_csSup hbdd ⟨hp₁, hp₁1⟩)
  have hAPβ : 1 ≤ ∫ v, anonymousReceipt β v ∂Measure.pi (fun j => valueLaw (F j)) := by
    obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup hne hbdd
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hev := eventually_integral_anonymousReceipt_lt_add (l := Filter.atTop)
      (R := fun _ => F) (P := u) (fun j => (hFp j).1) (fun j => (hFp j).2.1)
      (fun j => (hFp j).2.2)
      (fun j ε hε => Filter.Eventually.of_forall fun _ q _ => by rw [sub_self, abs_zero]; exact hε)
      (fun _ j => (hFp j).1) (fun _ j => (hFp j).2.2) (fun _ j => (hFp j).2.1)
      (by linarith : (0 : ℝ) < β) hu hε
    obtain ⟨m, hm⟩ := hev.exists
    linarith [(huS m).2]
  have hβgt : 1 < β := by
    rcases eq_or_lt_of_le hβ1 with h | h
    · rw [← h] at hAPβ; linarith
    · exact h
  refine ⟨β, hβgt, le_antisymm (hfeas β hβgt) hAPβ, fun p hp => ?_⟩
  by_contra hge
  push Not at hge
  exact absurd (le_csSup hbdd ⟨by linarith, hge⟩) (not_le.mpr hp)

end MathlibExt.GameTheory.MechanismDesign.JQCompact
