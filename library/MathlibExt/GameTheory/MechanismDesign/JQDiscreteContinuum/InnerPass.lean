/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.StepLoop

/-! # The inner pass of one SUBROUTINE iteration

One iteration of Algorithm 2 (Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763) processes the buyers
`k = 0, …, n - 1` in order. Buyer `k` receives a share `∆_k ≥ 0` of the step; the continuum
threshold moves by `R(γ_{k+1}) = R(γ_k) + ∆_k`; buyer `k`'s curve becomes
`innerCurve rr d ū k`: the DIMINISHed curve if `∆_k > 0`, and the old curve if `∆_k = 0`. The
`k`-th process compares the hybrid instance `{F̄_i}_{i<k} ∪ {F_i}_{i≥k}` before and after.

* `buyerPot_nonneg_all`: potentials are nonnegative at nonnegative prices, for every curve.
* `share_consequences`: a positive share with the selection invariant gives the potential bound,
  the positive denominator `e^{-∆} λ - (1 - e^{-∆}) > 0`, and `s(v) < 1`.
* `lemma20_E1_zero`: **the zero-share identity**: with `∆_k = 0`, `γ_{k+1} = γ_k`
  (`gamma_eq_of_zero`) and the curve is unchanged, and (E1) reads `0 ≤ 0`.
* `innerPass`: (E1) for every `k < n`, with shares that may vanish. Derived inside, for each `k`:
  `R(γ_k) = R(γ_0) + ∑_{i<k} ∆_i`; `γ_k ≤ γ_0`; buyer `k`'s slack on `[v_k, ū]` from (33) on
  `(1, ū]` and the decrements of the processed buyers (`slackAll_process`, with the zero-share
  buyers unchanged); for `∆_k > 0`, `γ_{k+1} < γ_k` and `ū ≤ γ_{k+1}` (Lemma 16.1, `le_gamma`).

This version requires `v_k < ū` for every buyer. The equality case `v_k = ū` (a buyer whose
monopoly price is the selected top: top-atom and retirement branches) is `innerPass_le` in
`InnerPassEq`.

Premises kept explicit: the outer data (`γ_k > 1`, `γ_0 ≤ γ*`, the shares and the selection
invariants for positive shares, `ū`, (33)); each buyer's state at the start of the iteration;
and the other buyers' quantile data for inequalities (6)–(7) (`hold1`, `hnew1`, `hqs*`, `hκ`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds curveOfOdds OddsData)

/-- **Potentials are nonnegative at nonnegative prices**, for every curve. -/
theorem buyerPot_nonneg_all (r : ℝ → ℝ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ buyerPot r p := by
  have hs0 : 0 ≤ sellQuantile r p := Real.sSup_nonneg fun q hq => hq.1.1
  have hs1 : sellQuantile r p ≤ 1 := Real.sSup_le (fun q hq => hq.1.2) zero_le_one
  rcases eq_or_lt_of_le (show 0 ≤ 1 - sellQuantile r p by linarith) with h | h
  · rw [buyerPot, ← h]
    simp [pricingPotential]
  · exact pricingPotential_const_nonneg hp h (by linarith)

/-- For `r` concave and continuous on `[0, 1]` with `r(0) = 0`, `1 < v < ub`, `lam > 0`,
`(valueLaw r).real (Iio p) < 1` on `(0, ub)`, `odds r p = p / lam` on `(0, v]`, `p / (1 + odds r
p) < v / (1 + v / lam)` for `p ∈ (v, ub)`, and `D ≤ buyerPotC r v q` for all `q < ub` (for any
real `D`; dropping `D > 0` is derived here):
we have `sellQuantile r v < 1`, `0 < exp (-D) * lam - (1 - exp (-D))`, `0 < exp (-D) * p - (1 -
exp (-D)) * odds r p` on `(0, ub)`, and `D ≤ buyerPot r q` on `[v, ub)`. -/
theorem share_consequences {r : ℝ → ℝ} {lam v ub D : ℝ}
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hv1 : 1 < v) (hvub : v < ub) (hlam : 0 < lam)
    (hF : ∀ p ∈ Ioo 0 ub, (valueLaw r).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam)
    (hrev : ∀ p ∈ Ioo v ub, p / (1 + odds r p) < v / (1 + v / lam))
    (hshare_sel : ∀ q, q < ub → D ≤ buyerPotC r v q) :
    sellQuantile r v < 1 ∧ 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)) ∧
      (∀ p ∈ Ioo 0 ub, 0 < Real.exp (-D) * p - (1 - Real.exp (-D)) * odds r p) ∧
      ∀ q ∈ Ico v ub, D ≤ buyerPot r q := by
  have hv0 : 0 < v := by linarith
  have hr0le : 0 ≤ r 0 := hr0.ge
  have hd0 : 0 < Real.exp (-D) := Real.exp_pos _
  obtain ⟨hYconv, -, hYeq⟩ := OddsCurve.odds_convexOn_Ioo hr hc hr0le hF
  have hYnn : ∀ p, 0 ≤ odds r p := OddsCurve.odds_nonneg hr hc hr0le
  have hgt : ∀ p ∈ Ioo v ub, p / lam < odds r p := fun p hp =>
    lt_odds_of_rev hlam hv0 hp.1 (hYnn p) (hrev p hp)
  have hsv1 : sellQuantile r v < 1 := by
    have hY := hYeq v ⟨hv0, hvub⟩
    rw [hlin v ⟨hv0, le_rfl⟩, valueLaw_real_Iio hr hc hr0le] at hY
    by_contra hge
    push Not at hge
    have h1 : sellQuantile r v = 1 := le_antisymm (sellQuantile_mem hc hr0le v).1.2 hge
    rw [h1, sub_self, zero_div] at hY
    have : 0 < v / lam := div_pos hv0 hlam
    linarith
  have hselq : ∀ q ∈ Ico v ub, D ≤ buyerPot r q := fun q hq => by
    have h := hshare_sel q hq.2
    rw [buyerPotC, max_eq_left hq.1] at h
    exact h
  have hsel : ∀ q ∈ Ico v ub, 1 ≤ Real.exp (-D) * (1 + q / odds r q) := by
    intro q hq
    have hq0 : 0 < q := hv0.trans_le hq.1
    have hFq := hF q ⟨hq0, hq.2⟩
    rw [valueLaw_real_Iio hr hc hr0le] at hFq
    have hs1q : sellQuantile r q < 1 :=
      (sellQuantile_antitone (r := r) hr0le hq.1).trans_lt hsv1
    exact sel_of_le_buyerPot hr hc hr0le hq0.le (by linarith) hs1q (hselq q hq)
  have hpot := hpot_of_selection hlam hv0 hvub hYconv hlin hgt hvub le_rfl hsel hd0
  have hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)) := by
    have := hpot v ⟨hv0, hvub⟩
    rw [hlin v ⟨hv0, le_rfl⟩] at this
    have e : Real.exp (-D) * v - (1 - Real.exp (-D)) * (v / lam) =
        v / lam * (Real.exp (-D) * lam - (1 - Real.exp (-D))) := by field_simp
    rw [e] at this
    exact pos_of_mul_pos_right this (div_pos hv0 hlam).le
  exact ⟨hsv1, hl, hpot, hselq⟩

/-- For `r` concave and continuous on `[0, 1]` with `r(0) = 0`, `1 < v < ub`, `lam > 0`,
`(valueLaw r).real (Iio p) < 1` on `(0, ub)`, `odds r p = p / lam` on `(0, v]`, `p / (1 + odds r
p) < v / (1 + v / lam)` for `p ∈ (v, ub)`, `D > 0`, and `D ≤ buyerPotC r v q` for all `q < ub`,
every `p ∈ (0, ub]` satisfies `buyerPot (diminishCurve r D ub) p = buyerPot r p - D`. -/
theorem buyerPot_share_Ioc {r : ℝ → ℝ} {lam v ub D : ℝ}
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hv1 : 1 < v) (hvub : v < ub) (hlam : 0 < lam)
    (hF : ∀ p ∈ Ioo 0 ub, (valueLaw r).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam)
    (hrev : ∀ p ∈ Ioo v ub, p / (1 + odds r p) < v / (1 + v / lam))
    (hDpos : 0 < D) (hshare_sel : ∀ q, q < ub → D ≤ buyerPotC r v q) {p : ℝ}
    (hp : p ∈ Ioc 0 ub) : buyerPot (diminishCurve r D ub) p = buyerPot r p - D := by
  obtain ⟨hsv1, hl, hpot, hselq⟩ :=
    share_consequences hr hc hr0 hv1 hvub hlam hF hlin hrev hshare_sel
  exact buyerPot_diminishCurve_Ioc hr hc hr0 hv1 hvub hlam hl hF hlin hpot hDpos.le hsv1 hselq hp

/-! ### The zero-share identity and the `γ` ordering -/

/-- A zero share leaves the continuum threshold unchanged. -/
theorem gamma_eq_of_zero {γ γ' : ℝ} (hγ : 1 < γ) (hγ' : 1 < γ') (hR : R γ' = R γ + 0) :
    γ' = γ := by
  rw [add_zero] at hR
  exact strictAntiOn_R.injOn hγ' hγ hR

/-- A positive share strictly lowers the continuum threshold. -/
theorem gamma_lt_of_pos {γ γ' D : ℝ} (hγ : 1 < γ) (hγ' : 1 < γ') (hR : R γ' = R γ + D)
    (hD : 0 < D) : γ' < γ := by
  by_contra h
  push Not at h
  rcases eq_or_lt_of_le h with h | h
  · rw [h] at hR; linarith
  · have := strictAntiOn_R hγ hγ' h
    linarith

/-- For any finite set `s`, curves `ρ i` and `r`, and real `γ`, `∫ x in γ..γ, (exp (-Q x) - exp
(-Q γ)) ≤ ∫ x in 1..γ, (∏ i ∈ s, virtualCDF (ρ i) x) * (virtualCDF r x * exp (-Q γ) - virtualCDF
r x * exp (-Q γ))` (both sides equal `0`). -/
theorem lemma20_E1_zero {ι : Type*} (s : Finset ι) (ρ : ι → ℝ → ℝ) (r : ℝ → ℝ) (γ : ℝ) :
    ∫ x in γ..γ, (Real.exp (-Q x) - Real.exp (-Q γ)) ≤
      ∫ x in (1 : ℝ)..γ, (∏ i ∈ s, virtualCDF (ρ i) x) *
        (virtualCDF r x * Real.exp (-Q γ) - virtualCDF r x * Real.exp (-Q γ)) := by
  simp

/-! ### The inner pass -/

/-- `innerCurve rr d ub i` is `diminishCurve (rr i) (d i) ub` if `0 < d i`, and `rr i`
otherwise. -/
noncomputable def innerCurve (rr : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (ub : ℝ) (i : ℕ) : ℝ → ℝ :=
  if 0 < d i then diminishCurve (rr i) (d i) ub else rr i

/-- `hybridCurve rr d ub k i` is `innerCurve rr d ub i` if `i < k`, and `rr i` otherwise. -/
noncomputable def hybridCurve (rr : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (ub : ℝ) (k i : ℕ) : ℝ → ℝ :=
  if i < k then innerCurve rr d ub i else rr i

/-- Let `1 < vs`, `0 < δs ≤ 1/2`, `0 < κ ≤ 1` and `Ds = (vs - 1) / (3 * γs^2) * κ * δs`. Let `1
< γ k` for `k ≤ n` and `γ 0 ≤ γs`. For `k < n` let `R (γ (k + 1)) = R (γ k) + d k` and `0 ≤ d k
≤ Ds`, and, when `0 < d k`, `d k ≤ buyerPotC (rr k) (vv k) q` for `q < ub` and `buyerPotC (rr k)
(vv k) p ≤ d k` for `p > ub`. Let `R (γ 0) + ∑ i ∈ Finset.range n, buyerPot (rr i) p ≤ R p - δs`
for `p ∈ (1, ub]`. For `k < n` let `rr k` be concave and continuous on `[0, 1]` with `rr k 0 =
0` and maximized at `sellQuantile (rr k) (vv k)`, with `1 ≤ rightSlope (rr k) u` on `(0,
sellQuantile (rr k) (vv k))` and `rightSlope (rr k) u ≤ γ k` on `(0, 1)`. Let `1 < vv k`, `vs ≤
vv k ≤ γs`, `vv k < ub` and `0 < lam k`, with `(valueLaw (rr k)).real (Iio p) < 1` on `(0, ub)`,
`odds (rr k) p = p / lam k` on `(0, vv k]`, and `p / (1 + odds (rr k) p) < vv k / (1 + vv k /
lam k)` on `(vv k, ub)`. For `i < n` let `virtualCDF (rr i) 1 = 1 - qold i` and `virtualCDF
(innerCurve rr d ub i) 1 = 1 - qnew i`, with `qold i ≤ qs i`, `qnew i ≤ qs i` and `0 ≤ qs i ≤
1`, and let `κ ≤ ∏ i ∈ Finset.range n, (1 - qs i)`. Then for every `k < n`, `∫ x in γ (k + 1)..γ
k, (exp (-Q x) - exp (-Q (γ (k + 1)))) ≤ ∫ x in 1..γ k, (∏ i ∈ (Finset.range n).erase k,
virtualCDF (hybridCurve rr d ub k i) x) * (virtualCDF (rr k) x * exp (-Q (γ k)) - virtualCDF
(innerCurve rr d ub k) x * exp (-Q (γ (k + 1))))`. -/
theorem innerPass {n : ℕ} {rr : ℕ → ℝ → ℝ} {d vv lam qold qnew qs γ : ℕ → ℝ}
    {κ γs Ds δs vs ub : ℝ}
    (hvs : 1 < vs) (hδ0 : 0 < δs) (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    -- the outer data
    (hγpos : ∀ k ≤ n, 1 < γ k) (hγ0 : γ 0 ≤ γs)
    (hRstep : ∀ k < n, R (γ (k + 1)) = R (γ k) + d k)
    (hd0 : ∀ k < n, 0 ≤ d k) (hdDs : ∀ k < n, d k ≤ Ds)
    (hsel : ∀ k < n, 0 < d k → ∀ q, q < ub → d k ≤ buyerPotC (rr k) (vv k) q)
    (hbey : ∀ k < n, 0 < d k → ∀ p, ub < p → buyerPotC (rr k) (vv k) p ≤ d k)
    (h33 : ∀ p ∈ Ioc 1 ub, R (γ 0) + ∑ i ∈ Finset.range n, buyerPot (rr i) p ≤ R p - δs)
    -- each buyer at the start of the iteration
    (hr : ∀ k < n, ConcaveOn ℝ (Icc 0 1) (rr k)) (hc : ∀ k < n, ContinuousOn (rr k) (Icc 0 1))
    (hr0 : ∀ k < n, rr k 0 = 0)
    (hmax : ∀ k < n, ∀ x ∈ Icc (0 : ℝ) 1, rr k x ≤ rr k (sellQuantile (rr k) (vv k)))
    (hC1 : ∀ k < n, ∀ u ∈ Ioo 0 (sellQuantile (rr k) (vv k)), 1 ≤ rightSlope (rr k) u)
    (htop : ∀ k < n, ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope (rr k) u ≤ γ k)
    (hv1 : ∀ k < n, 1 < vv k) (hvvs : ∀ k < n, vs ≤ vv k) (hvγs : ∀ k < n, vv k ≤ γs)
    (hvub : ∀ k < n, vv k < ub) (hlam : ∀ k < n, 0 < lam k)
    (hF : ∀ k < n, ∀ p ∈ Ioo 0 ub, (valueLaw (rr k)).real (Iio p) < 1)
    (hlin : ∀ k < n, ∀ p ∈ Ioc 0 (vv k), odds (rr k) p = p / lam k)
    (hrev : ∀ k < n, ∀ p ∈ Ioo (vv k) ub,
      p / (1 + odds (rr k) p) < vv k / (1 + vv k / lam k))
    -- the other buyers' quantile data, inequalities (6)–(7)
    (hold1 : ∀ i < n, virtualCDF (rr i) 1 = 1 - qold i)
    (hnew1 : ∀ i < n, virtualCDF (innerCurve rr d ub i) 1 = 1 - qnew i)
    (hqold : ∀ i < n, qold i ≤ qs i) (hqnew : ∀ i < n, qnew i ≤ qs i)
    (hqs0 : ∀ i < n, 0 ≤ qs i) (hqs1 : ∀ i < n, qs i ≤ 1)
    (hκ : κ ≤ ∏ i ∈ Finset.range n, (1 - qs i)) :
    ∀ k < n,
      ∫ x in γ (k + 1)..γ k, (Real.exp (-Q x) - Real.exp (-Q (γ (k + 1)))) ≤
        ∫ x in (1 : ℝ)..γ k, (∏ i ∈ (Finset.range n).erase k,
            virtualCDF (hybridCurve rr d ub k i) x) *
          (virtualCDF (rr k) x * Real.exp (-Q (γ k)) -
            virtualCDF (innerCurve rr d ub k) x * Real.exp (-Q (γ (k + 1)))) := by
  intro k hk
  -- `R(γ_j) = R(γ_0) + ∑_{i<j} ∆_i` and `γ_j ≤ γ_0`
  have hRsum : ∀ j ≤ n, R (γ j) = R (γ 0) + ∑ i ∈ Finset.range j, d i := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [hRstep j (by omega), ih (by omega), Finset.sum_range_succ]
      ring
  have hγle : ∀ j ≤ n, γ j ≤ γ 0 := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
      intro hj
      exact (gamma_le (hγpos j (by omega)) (hγpos (j + 1) hj) (hRstep j (by omega))
        (hd0 j (by omega))).trans (ih (by omega))
  have hγk : γ k ≤ γs := (hγle k hk.le).trans hγ0
  have hk1 : 1 < γ k := hγpos k hk.le
  have hk1' : 1 < γ (k + 1) := hγpos (k + 1) hk
  set v := vv k with hv
  have hv0 : 0 < v := by linarith [hv1 k hk]
  have hub1 : 1 < ub := (hv1 k hk).trans (hvub k hk)
  -- `∆* ≤ δ*`
  have hDsδ : Ds ≤ δs := by
    have hγs1 : 1 < γs := (hv1 k hk).trans_le (hvγs k hk)
    have hvsγ : vs ≤ γs := (hvvs k hk).trans (hvγs k hk)
    have hsq : γs ≤ γs ^ 2 := by nlinarith
    have hfrac : (vs - 1) / (3 * γs ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hfrac0 : 0 ≤ (vs - 1) / (3 * γs ^ 2) := div_nonneg (by linarith) (by positivity)
    have h1 : (vs - 1) / (3 * γs ^ 2) * κ ≤ 1 :=
      (mul_le_mul hfrac hκ1 hκ0.le zero_le_one).trans (by norm_num)
    rw [hDs_def]
    exact mul_le_of_le_one_left hδ0.le h1
  -- the processed and the remaining buyers
  set A := (Finset.range n).filter (· < k) with hA
  set B := (Finset.range n).filter (fun i => ¬ i < k) with hB
  have hkB : k ∈ B := Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, lt_irrefl k⟩
  have hAB : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
  have hAr : A = Finset.range k := by
    ext i; simp only [hA, Finset.mem_filter, Finset.mem_range]; omega
  have hUr : A ∪ B = Finset.range n :=
    Finset.filter_union_filter_not_eq (fun i => i < k) (Finset.range n)
  -- the decrements of the processed buyers on `[v, ū]`
  have hdim : ∀ i ∈ A, ∀ p ∈ Icc v ub,
      buyerPot (innerCurve rr d ub i) p = buyerPot (rr i) p - d i := by
    intro i hi p hp
    have hin : i < n := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    unfold innerCurve
    split_ifs with hdi
    · exact buyerPot_share_Ioc (hr i hin) (hc i hin) (hr0 i hin) (hv1 i hin) (hvub i hin)
        (hlam i hin) (hF i hin) (hlin i hin) (hrev i hin) hdi (hsel i hin hdi)
        ⟨hv0.trans_le hp.1, hp.2⟩
    · have : d i = 0 := le_antisymm (not_lt.1 hdi) (hd0 i hin)
      rw [this, sub_zero]
  -- buyer `k`'s slack on `[v, ū]`
  have hslackAll := slackAll_process (rr := rr) (rb := innerCurve rr d ub) hkB hAB hdim
    (fun i _ p hp => buyerPot_nonneg_all _ (hv0.trans_le hp.1).le)
    (fun i _ p hp => buyerPot_nonneg_all _ (hv0.trans_le hp.1).le)
    (Rγk := R (γ k)) (Rγ := R (γ 0)) (by rw [hAr]; exact hRsum k hk.le)
    (fun p hp => by
      rw [hUr]
      exact h33 p ⟨(hv1 k hk).trans_le hp.1, hp.2⟩)
  rcases eq_or_lt_of_le (hd0 k hk) with hdk | hdk
  · -- zero share
    have hγeq : γ (k + 1) = γ k :=
      gamma_eq_of_zero hk1 hk1' (by rw [hRstep k hk, ← hdk])
    have hcurve : innerCurve rr d ub k = rr k := by
      have hnot : ¬ (0 < d k) := by rw [← hdk]; exact lt_irrefl 0
      simp only [innerCurve, hnot, ↓reduceIte]
    rw [hγeq, hcurve]
    exact lemma20_E1_zero _ _ _ _
  · -- positive share
    have hγlt : γ (k + 1) < γ k := gamma_lt_of_pos hk1 hk1' (hRstep k hk) hdk
    have hsv1 := (share_consequences (hr k hk) (hc k hk) (hr0 k hk) (hv1 k hk) (hvub k hk)
      (hlam k hk) (hF k hk) (hlin k hk) (hrev k hk) (hsel k hk hdk)).1
    have hubγ' : ub ≤ γ (k + 1) := by
      have hsl := hslackAll ub ⟨(hvub k hk).le, le_rfl⟩
      rw [← buyerPot_eq'] at hsl
      exact le_gamma hub1 hk1' (hRstep k hk) hsl (buyerPot_nonneg_all _ (by linarith))
        ((hdDs k hk).trans hDsδ)
    have hcurve : innerCurve rr d ub k = diminishCurve (rr k) (d k) ub := by
      simp only [innerCurve, hdk, ↓reduceIte]
    rw [hcurve]
    -- the other buyers
    have hκ' : κ ≤ ∏ i ∈ (Finset.range n).erase k, (1 - qs i) := by
      have hmem : k ∈ Finset.range n := Finset.mem_range.2 hk
      rw [← Finset.mul_prod_erase (Finset.range n) (fun i => 1 - qs i) hmem] at hκ
      have hP : 0 ≤ ∏ i ∈ (Finset.range n).erase k, (1 - qs i) :=
        Finset.prod_nonneg fun i hi => by
          linarith [hqs1 i (Finset.mem_range.1 (Finset.mem_of_mem_erase hi))]
      have h1 : 1 - qs k ≤ 1 := by linarith [hqs0 k hk]
      have h2 := mul_le_mul_of_nonneg_right h1 hP
      rw [one_mul] at h2
      exact hκ.trans h2
    refine lemma20_E1_share ((Finset.range n).erase k) (hybridCurve rr d ub k)
      (qo := fun i => if i < k then qnew i else qold i) (qs := qs)
      hvs (hvvs k hk) (hvγs k hk) hk1' hγlt hγk (hRstep k hk) hdk (hdDs k hk) hδ0 hδ1 hκ0 hκ1
      hDs_def (fun i hi => ?_) (fun i hi => ?_)
      (fun i hi => hqs1 i (Finset.mem_range.1 (Finset.mem_of_mem_erase hi))) hκ'
      (hr k hk) (hc k hk) (hr0 k hk) (hmax k hk) (hC1 k hk) (htop k hk) (hv1 k hk) (hvub k hk)
      hubγ' (hlam k hk) (hF k hk) (hlin k hk) (hrev k hk) (hsel k hk hdk) (hbey k hk hdk)
      hslackAll
    · have hin := Finset.mem_range.1 (Finset.mem_of_mem_erase hi)
      unfold hybridCurve
      split_ifs
      · exact hnew1 i hin
      · exact hold1 i hin
    · have hin := Finset.mem_range.1 (Finset.mem_of_mem_erase hi)
      split_ifs
      · exact hqnew i hin
      · exact hqold i hin

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
