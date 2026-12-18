/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.OuterLoop
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.StepInterface

@[expose] public section

/-! # The next state of SUBROUTINE: cap, zero-share support, surviving buyers

This file follows an **alternative share rule**, not the paper's DIMINISH order: the shares are
the ones `multiBuyer_selection` produces (each share between the right and left limits of the
buyer's potential at `ū`), not the greedy split over the atom set `W` of Algorithm 3 of Jin, Lu,
Qi, Tang and Xiao (arXiv:1811.00763). No equivalence with the paper's allocation is proved.

* `cap_le_gamma`, `cap_le_gamma_pass`: the old cap `u` lies below every threshold of the pass
  (the `γ̄ ≥ u` part of Lemma 16.1), from the slack (33) on `(1, u]` and `∆ ≤ δ*`; with
  `htop_of_cap` this derives the per-process premise `slopes ≤ γ_k` from the cap.
* `cap_of_zero_share`: under the alternative rule a buyer with zero share has no value above `ū`.
* `shares_exist`: the alternative rule's `ū` and shares exist at every state with a positive
  active buyer.
* `BuyerState` and its preservation for a surviving buyer: zero share (`state_zero_share`),
  interior (`state_interior`, `v < ū`) and top atom (`state_top`, `v = ū`). A retiring buyer
  is removed (`OuterLoop.innerCurveEq_retired`).
-/

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds curveOfOdds OddsData)

variable {r : ℝ → ℝ}

/-! ### The cap lies below every threshold -/

/-- **`γ_k ≥ u`** (Lemma 16.1). -/
theorem cap_le_gamma {ι : Type*} (s : Finset ι) {Ψ : ι → ℝ → ℝ} {γ γk u δ D : ℝ}
    (hγk1 : 1 < γk) (hRk : R γk ≤ R γ + D) (hDδ : D ≤ δ)
    (hslack : ∀ p ∈ Ioc 1 u, R γ + ∑ i ∈ s, Ψ i p ≤ R p - δ)
    (hnn : ∀ i ∈ s, ∀ p, 0 < p → 0 ≤ Ψ i p) : u ≤ γk := by
  by_contra h
  push Not at h
  have hu1 : 1 < u := hγk1.trans h
  have hRu : R u < R γk := strictAntiOn_R hγk1 hu1 h
  have hs := hslack u ⟨hu1, le_rfl⟩
  have h0 : 0 ≤ ∑ i ∈ s, Ψ i u := Finset.sum_nonneg fun i hi => hnn i hi u (by linarith)
  linarith

/-- For `n` steps with `1 < γ k`, `R (γ (k + 1)) = R (γ k) + d k`, `0 ≤ d k`, `∑ i ∈
Finset.range n, d i ≤ δ`, nonnegative potentials `Ψ i p` for `p > 0`, and initial slack `R (γ 0)
+ ∑ i ∈ Finset.range n, Ψ i p ≤ R p - δ` on `(1, u]`, we have `u ≤ γ k` for every `k ≤ n`. -/
theorem cap_le_gamma_pass {n : ℕ} {Ψ : ℕ → ℝ → ℝ} {d γ : ℕ → ℝ} {u δ : ℝ}
    (hγpos : ∀ k ≤ n, 1 < γ k) (hRstep : ∀ k < n, R (γ (k + 1)) = R (γ k) + d k)
    (hd0 : ∀ k < n, 0 ≤ d k) (hsum : ∑ i ∈ Finset.range n, d i ≤ δ)
    (hslack : ∀ p ∈ Ioc 1 u, R (γ 0) + ∑ i ∈ Finset.range n, Ψ i p ≤ R p - δ)
    (hnn : ∀ i < n, ∀ p, 0 < p → 0 ≤ Ψ i p) : ∀ k ≤ n, u ≤ γ k := by
  have hRsum : ∀ k ≤ n, R (γ k) = R (γ 0) + ∑ i ∈ Finset.range k, d i := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih => rw [hRstep j (by omega), ih (by omega), Finset.sum_range_succ]; ring
  intro k hk
  refine cap_le_gamma (Finset.range n) (hγpos k hk) (D := ∑ i ∈ Finset.range n, d i) ?_ hsum
    hslack fun i hi => hnn i (Finset.mem_range.1 hi)
  rw [hRsum k hk]
  have : ∑ i ∈ Finset.range k, d i ≤ ∑ i ∈ Finset.range n, d i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hi) hk))
      (fun i hi _ => hd0 i (Finset.mem_range.1 hi))
  linarith

/-- For `r` concave on `[0, 1]` with `r(0) = 0`, price cap `r x ≤ u * x` on `[0, 1]`, and `u ≤
γk`, every `w ∈ (0, 1)` satisfies `rightSlope r w ≤ γk`. -/
theorem htop_of_cap (hr : ConcaveOn ℝ (Icc 0 1) r) (hr0 : r 0 = 0) {u γk : ℝ}
    (hcap : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ u * x) (hu : u ≤ γk) :
    ∀ w ∈ Ioo (0 : ℝ) 1, rightSlope r w ≤ γk := fun _ hw =>
  (rightSlope_le_of_cap hr hr0.ge hcap hw).trans hu

/-! ### Zero share under the alternative rule -/

/-- For `r` continuous on `[0, 1]` with `r(0) ≥ 0`, `p > 0`, `sellQuantile r p < 1` and
`buyerPot r p ≤ 0`, `sellQuantile r p = 0`. -/
theorem sellQuantile_eq_zero_of_pot (hc : ContinuousOn r (Icc 0 1)) (hr0 : 0 ≤ r 0) {p : ℝ}
    (hp : 0 < p) (hs1 : sellQuantile r p < 1) (h : buyerPot r p ≤ 0) : sellQuantile r p = 0 := by
  have hs0 := (sellQuantile_mem hc hr0 p).1.1
  by_contra hne
  have hspos : 0 < sellQuantile r p := lt_of_le_of_ne hs0 (Ne.symm hne)
  have hpos : 0 < p * (sellQuantile r p / (1 - sellQuantile r p)) :=
    mul_pos hp (div_pos hspos (by linarith))
  simp only [buyerPot, pricingPotential, sub_sub_cancel] at h
  have := Real.log_pos
    (by linarith : (1 : ℝ) < 1 + p * (sellQuantile r p / (1 - sellQuantile r p)))
  linarith

/-- **Zero-share support.** A buyer whose clamped potential has right limit `≤ 0` at `ū` (as a
zero share forces under the alternative rule) has no value above `ū`. -/
theorem cap_of_zero_share (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hr0 : r 0 = 0) {v ub : ℝ} (hv0 : 0 < v) (hvub : v ≤ ub) (hs1 : sellQuantile r v < 1)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r (sellQuantile r v))
    (hlow : Function.rightLim (buyerPotC r v) ub ≤ 0) : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ ub * x := by
  have hanti := antitone_buyerPotC (antitoneOn_buyerPot hr hc hr0.ge hv0 hs1 hmax)
  refine cap_of_rightQuantile_zero hr0 fun p hp => le_of_eq ?_
  have hvp : v ≤ p := hvub.trans hp.le
  have hle : buyerPot r p ≤ 0 := by
    have h := (hanti.le_rightLim hp).trans hlow
    rwa [buyerPotC, max_eq_left hvp] at h
  exact sellQuantile_eq_zero_of_pot hc hr0.ge (hv0.trans_le hvp)
    ((sellQuantile_antitone hr0.ge hvp).trans_lt hs1) hle

/-! ### The per-buyer state -/

/-- Per-buyer invariant for an active curve `r` with linear-odds parameter `lam`, monopoly price
`v`, and common support cap `u`: `r` is concave and continuous on `[0, 1]` with `r(0) = 0`, `1 <
v ≤ u`, `lam > 0`, `odds r p = p / lam` on `(0, v]`, `p / (1 + odds r p) < v / (1 + v / lam)`
for `p ∈ (v, u)`, `(valueLaw r).real (Iio p) < 1` for `p ∈ (0, u)`, `r (sellQuantile r v)`
maximizes `r` on `[0, 1]`, `1 ≤ rightSlope r w` for `w ∈ (0, sellQuantile r v)`, and `r x ≤ u *
x` for `x ∈ [0, 1]`. -/
structure BuyerState (r : ℝ → ℝ) (lam v u : ℝ) : Prop where
  concave : ConcaveOn ℝ (Icc 0 1) r
  cont : ContinuousOn r (Icc 0 1)
  zero : r 0 = 0
  one_lt : 1 < v
  le_cap : v ≤ u
  lam_pos : 0 < lam
  lt_one : ∀ p ∈ Ioo 0 u, (valueLaw r).real (Iio p) < 1
  lin : ∀ p ∈ Ioc 0 v, odds r p = p / lam
  rev : ∀ p ∈ Ioo v u, p / (1 + odds r p) < v / (1 + v / lam)
  max : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r (sellQuantile r v)
  c1 : ∀ w ∈ Ioo 0 (sellQuantile r v), 1 ≤ rightSlope r w
  cap : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ u * x

/-- Every buyer state satisfies `sellQuantile r v < 1`. -/
theorem BuyerState.sell_lt_one {lam v u : ℝ} (h : BuyerState r lam v u) :
    sellQuantile r v < 1 :=
  sellQuantile_lt_one_of_odds h.concave h.cont h.zero.ge (by linarith [h.one_lt]) h.lam_pos
    (h.lin v ⟨by linarith [h.one_lt], le_rfl⟩)

/-- For a finite active set `s` with `BuyerState (rr i) (lam i) (vv i) u` (`i ∈ s`), `k ∈ s`
with `vv i ≤ vv k` for every `i ∈ s` and `0 < buyerPot (rr k) (vv k)`, `0 < Ds`, and `D = min Ds
(∑ i ∈ s, buyerPotC (rr i) (vv i) (vv k))`, there exist `ub ∈ [vv k, u]` and shares `d : ℕ → ℝ`
with `0 ≤ d i`, `Function.rightLim (buyerPotC (rr i) (vv i)) ub ≤ d i ≤ Function.leftLim
(buyerPotC (rr i) (vv i)) ub`, `∑ i ∈ s, d i = D`, `d i ≤ buyerPotC (rr i) (vv i) q` (`q < ub`),
and `buyerPotC (rr i) (vv i) p ≤ d i` (`p > ub`). -/
theorem shares_exist {s : Finset ℕ} {rr : ℕ → ℝ → ℝ} {lam vv : ℕ → ℝ} {k : ℕ} {u D Ds : ℝ}
    (hst : ∀ i ∈ s, BuyerState (rr i) (lam i) (vv i) u) (hk : k ∈ s)
    (_hvmax : ∀ i ∈ s, vv i ≤ vv k) (hact : 0 < buyerPot (rr k) (vv k)) (hDs : 0 < Ds)
    (hD : D = min Ds (∑ i ∈ s, buyerPotC (rr i) (vv i) (vv k))) :
    ∃ ub : ℝ, ∃ d : ℕ → ℝ, vv k ≤ ub ∧ ub ≤ u ∧
      (∀ i ∈ s, 0 ≤ d i ∧ Function.rightLim (buyerPotC (rr i) (vv i)) ub ≤ d i ∧
        d i ≤ Function.leftLim (buyerPotC (rr i) (vv i)) ub) ∧
      ∑ i ∈ s, d i = D ∧
      (∀ i ∈ s, ∀ q, q < ub → d i ≤ buyerPotC (rr i) (vv i) q) ∧
      (∀ i ∈ s, ∀ p, ub < p → buyerPotC (rr i) (vv i) p ≤ d i) := by
  have hanti : ∀ i ∈ s, Antitone (buyerPotC (rr i) (vv i)) := fun i hi =>
    antitone_buyerPotC (antitoneOn_buyerPot (hst i hi).concave (hst i hi).cont
      (hst i hi).zero.ge (by linarith [(hst i hi).one_lt]) (hst i hi).sell_lt_one (hst i hi).max)
  have hzero : ∀ i ∈ s, ∀ p, u < p → buyerPotC (rr i) (vv i) p = 0 := fun i hi p hp =>
    buyerPotC_eq_zero (hst i hi).concave (hst i hi).cont (hst i hi).zero.ge (hst i hi).cap hp
  have hkC : buyerPotC (rr k) (vv k) (vv k) = buyerPot (rr k) (vv k) := by
    rw [buyerPotC, max_self]
  have hk' : 0 < buyerPotC (rr k) (vv k) (vv k) := by rw [hkC]; exact hact
  have hpos : 0 < ∑ i ∈ s, buyerPotC (rr i) (vv i) (vv k) := by
    refine hk'.trans_le (Finset.single_le_sum
      (f := fun i => buyerPotC (rr i) (vv i) (vv k)) (fun i hi => ?_) hk)
    exact buyerPot_nonneg_all _ (by linarith [(hst i hi).one_lt, le_max_right (vv k) (vv i)])
  have hD0 : 0 < D := by rw [hD]; exact lt_min hDs hpos
  have hDv : D ≤ ∑ i ∈ s, buyerPotC (rr i) (vv i) (vv k) := by rw [hD]; exact min_le_right _ _
  obtain ⟨h1, h2, -, -, -, -, d, hd, hsum, hsel, hbey, -⟩ :=
    multiBuyer_selection s hanti hzero hD0 (hst k hk).le_cap hDv
  refine ⟨_, d, h1, h2, fun i hi => ⟨?_, hd i hi⟩, hsum, hsel, hbey⟩
  set ub := selectTotal s (fun i => buyerPotC (rr i) (vv i)) D (vv k) u
  have h0 : 0 ≤ buyerPotC (rr i) (vv i) (ub + 1) :=
    buyerPot_nonneg_all _ (by linarith [(hst i hi).one_lt, le_max_right (ub + 1) (vv i)])
  exact h0.trans (((hanti i hi).le_rightLim (lt_add_one ub)).trans (hd i hi).1)

/-! ### Surviving buyers -/

/-- Given `BuyerState r lam v u`, `v ≤ ub ≤ u`, and `Function.rightLim (buyerPotC r v) ub ≤ 0`,
the unchanged curve `r` satisfies `BuyerState r lam v ub`. -/
theorem state_zero_share {lam v u ub : ℝ} (h : BuyerState r lam v u) (hvub : v ≤ ub)
    (hubu : ub ≤ u) (hlow : Function.rightLim (buyerPotC r v) ub ≤ 0) : BuyerState r lam v ub where
  concave := h.concave
  cont := h.cont
  zero := h.zero
  one_lt := h.one_lt
  le_cap := hvub
  lam_pos := h.lam_pos
  lt_one := fun p hp => h.lt_one p ⟨hp.1, hp.2.trans_le hubu⟩
  lin := h.lin
  rev := fun p hp => h.rev p ⟨hp.1, hp.2.trans_le hubu⟩
  max := h.max
  c1 := h.c1
  cap := cap_of_zero_share h.concave h.cont h.zero (by linarith [h.one_lt]) hvub h.sell_lt_one
    h.max hlow

/-- Given `BuyerState r lam v u`, `v < ub ≤ u`, `0 < D`, and `D ≤ buyerPotC r v q` for all `q <
ub`, `diminishCurve r D ub` satisfies `BuyerState (diminishCurve r D ub) (Real.exp (-D) * lam -
(1 - Real.exp (-D))) v ub`. -/
theorem state_interior {lam v u ub D : ℝ} (h : BuyerState r lam v u) (hvub : v < ub)
    (hubu : ub ≤ u) (hDpos : 0 < D) (hsel : ∀ q, q < ub → D ≤ buyerPotC r v q) :
    BuyerState (diminishCurve r D ub) (Real.exp (-D) * lam - (1 - Real.exp (-D))) v ub := by
  have hF : ∀ p ∈ Ioo 0 ub, (valueLaw r).real (Iio p) < 1 := fun p hp =>
    h.lt_one p ⟨hp.1, hp.2.trans_le hubu⟩
  have hrev : ∀ p ∈ Ioo v ub, p / (1 + odds r p) < v / (1 + v / lam) := fun p hp =>
    h.rev p ⟨hp.1, hp.2.trans_le hubu⟩
  obtain ⟨-, hl, hpot, -⟩ := share_consequences h.concave h.cont h.zero h.one_lt hvub h.lam_pos
    hF h.lin hrev hDpos hsel
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9, -, h11⟩ :=
    diminishBuyer_next h.concave h.cont h.zero h.one_lt hvub le_rfl h.lam_pos hDpos.le hl hF
      h.lin hrev hpot h.c1
  exact ⟨h1, h2, h3, h.one_lt, hvub.le, hl, h7, h5, h6, h9, h8,
    fun x hx => (h11 x hx).trans_eq (mul_comm _ _)⟩

/-- Given `BuyerState r lam v u` and `0 < D < buyerPot r v`, `diminishCurve r D v` satisfies
`BuyerState (diminishCurve r D v) (Real.exp (-D) * lam - (1 - Real.exp (-D))) v v`. -/
theorem state_top {lam v u D : ℝ} (h : BuyerState r lam v u) (hDpos : 0 < D)
    (hDlt : D < buyerPot r v) :
    BuyerState (diminishCurve r D v) (Real.exp (-D) * lam - (1 - Real.exp (-D))) v v := by
  have hv0 : 0 < v := by linarith [h.one_lt]
  have hpotv := buyerPot_eq_log_of_odds h.concave h.cont h.zero.ge hv0 h.lam_pos
    (h.lin v ⟨hv0, le_rfl⟩)
  have hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)) :=
    hl_of_lt_log h.lam_pos (by rw [← hpotv]; exact hDlt)
  set μ := Real.exp (-D) * lam - (1 - Real.exp (-D)) with hμ
  have hcurve : diminishCurve r D v = curveOfOdds v fun x => x / μ := by
    unfold diminishCurve
    exact JQTopAtom.curveOfOdds_congr fun x hx => by
      rw [h.lin x ⟨hx.1, hx.2.le⟩]
      exact topOdds_linear hx.1 h.lam_pos hl
  have hOD := JQTopAtom.oddsData_linear hv0 hl
  obtain ⟨-, -, -, -, hmax', -, hsell, -, -, -, -, -, hC1', -⟩ :=
    JQTopAtom.diminishTop_data h.concave h.cont h.zero h.one_lt le_rfl h.lam_pos hDpos.le hl h.lin
  rw [← hsell] at hmax' hC1'
  have hcont : Continuous (fun x : ℝ => x / μ) := continuous_id.div_const μ
  refine ⟨?_, ?_, ?_, h.one_lt, le_rfl, hl, fun p hp => ?_, fun p hp => ?_,
    fun p hp => absurd hp.2 (not_lt.2 hp.1.le), fun x hx => ?_, fun w hw => ?_, fun x hx => ?_⟩
  · rw [hcurve]; exact hOD.concaveOn_curve
  · rw [hcurve]; exact hOD.continuousOn_curve
  · rw [hcurve]; exact hOD.curve_zero
  · have hpos : (0 : ℝ) < 1 + p / μ := by linarith [div_pos hp.1 hl]
    have hF := hOD.valueLaw_real_Iio_curve hp
    change (valueLaw (curveOfOdds v fun x => x / μ)).real (Iio p) = p / μ / (1 + p / μ) at hF
    rw [hcurve, hF, div_lt_one hpos]
    linarith
  · rw [hcurve]
    rcases lt_or_eq_of_le hp.2 with hlt | heq
    · exact odds_curveOfOdds hOD ⟨hp.1, hlt⟩
    · have hs : sellQuantile (curveOfOdds v fun x => x / μ) p = 1 / (1 + p / μ) := by
        rw [heq]
        exact hOD.sellQuantile_curve_top_of_tendsto
          ((hcont.tendsto v).mono_left nhdsWithin_le_nhds)
      have hpos : (0 : ℝ) < 1 + p / μ := by linarith [div_pos hp.1 hl]
      have hs0 : 0 < sellQuantile (curveOfOdds v fun x => x / μ) p := by
        rw [hs]; exact div_pos one_pos hpos
      rw [OddsCurve.odds_eq hOD.concaveOn_curve hOD.continuousOn_curve hOD.curve_zero.ge hs0, hs,
        one_div_one_div]
      ring
  · exact hmax' x hx
  · exact hC1' w hw
  · rw [hcurve]; exact (hOD.curve_le_mul hx).trans_eq (mul_comm _ _)

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
