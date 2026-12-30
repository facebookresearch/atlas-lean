/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ChemicalMasterLinearProgrammingBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convergence of the linear-programming bounds of a chemical master equation

For a stochastic reaction network `crn` on a state space `S ⊆ ℕ^n`, a weight `w ≥ 0` on the
states with finite sublevel sets `{x ∈ S | w x < r}` and a constant `c`, this module describes the
lower and upper linear-programming bounds `lpLowerBound` and `lpUpperBound` of
`Domains.Biology.Dynamics.ChemicalMasterLinearProgrammingBounds` as the truncation level `r` tends
to infinity.

## Main results

* `convergence_of_lp_bounds`: if every stationary solution `π` of the chemical master equation
  has `⟨w⟩_π ≤ c`, then for every `f` such that, for each `ε > 0`, `|f| ≤ ε w` on the states of
  `S` outside a large enough truncation, `f` is integrable against every stationary solution and
  the lower and upper bounds converge to the
  infimum and the supremum of `⟨f⟩_π` over the stationary solutions; if the stationary solution
  `π` is unique, both bounds converge to `⟨f⟩_π`, and the averages of every bounded function
  against feasible points of the polytopes at levels tending to infinity converge to its average
  against `π`.
-/

public section

namespace Domains.Biology.Dynamics.ChemicalMasterLinearProgrammingBounds

open Filter Topology
open WantedExt.Biology.ChemicalMasterMomentBoundsWanted (IsStationarySolution)
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion (StochasticCRN)
open scoped NNReal

variable {n m : ℕ} (crn : StochasticCRN (Fin n) (Fin m)) (S : Set (Fin n → ℕ))
  (w : (Fin n → ℕ) → ℝ≥0)

/-! ### Tails and limits -/

-- If `|f| ≤ δ w` on the states of `S` with `w ≥ R`, the average of `f` against a nonnegative
-- function `q` vanishing off `S`, with `⟨w⟩_q ≤ c`, differs from its partial sum over the finite
-- truncation `{x ∈ S | w x < R}` by at most `δ c`.
private theorem abs_tsum_sub_sum_le {f q : (Fin n → ℕ) → ℝ} {δ R c : ℝ} (hδ : 0 ≤ δ)
    (hfR : ∀ x ∈ S, R ≤ w x → |f x| ≤ δ * w x) (hq0 : ∀ x, 0 ≤ q x) (hqS : ∀ x ∉ S, q x = 0)
    (hfq : Summable fun x => f x * q x) (hwq : Summable fun x => (w x : ℝ) * q x)
    (hcq : ∑' x, (w x : ℝ) * q x ≤ c) (hF : {x | x ∈ S ∧ (w x : ℝ) < R}.Finite) :
    |∑' x, f x * q x - ∑ x ∈ hF.toFinset, f x * q x| ≤ δ * c := by
  set A := {x | x ∈ S ∧ (w x : ℝ) < R}
  have hin : ∑' x, A.indicator (fun x => f x * q x) x = ∑ x ∈ hF.toFinset, f x * q x := by
    rw [tsum_eq_sum (s := hF.toFinset) fun x hx =>
      Set.indicator_of_notMem (fun h => hx (hF.mem_toFinset.2 h)) _]
    exact Finset.sum_congr rfl fun x hx => Set.indicator_of_mem (hF.mem_toFinset.1 hx) _
  have hsplit : ∑' x, f x * q x = ∑' x, A.indicator (fun x => f x * q x) x +
      ∑' x, Aᶜ.indicator (fun x => f x * q x) x := by
    rw [← (hfq.indicator A).tsum_add (hfq.indicator Aᶜ)]
    exact tsum_congr fun x => (Set.indicator_self_add_compl_apply A (fun x => f x * q x) x).symm
  have hbound : ∀ x, ‖Aᶜ.indicator (fun x => f x * q x) x‖ ≤ δ * ((w x : ℝ) * q x) := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx), norm_zero]
      exact mul_nonneg hδ (mul_nonneg (w x).2 (hq0 x))
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq0 x)]
      by_cases hS : x ∈ S
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hfR x hS (not_lt.1 fun h => hx ⟨hS, h⟩)) (hq0 x)
      · rw [hqS x hS, mul_zero, mul_zero, mul_zero]
  have hnorm : Summable fun x => ‖Aᶜ.indicator (fun x => f x * q x) x‖ :=
    Summable.of_nonneg_of_le (fun x => norm_nonneg _) hbound (hwq.mul_left δ)
  rw [hsplit, hin, add_sub_cancel_left]
  calc |∑' x, Aᶜ.indicator (fun x => f x * q x) x|
      = ‖∑' x, Aᶜ.indicator (fun x => f x * q x) x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' x, ‖Aᶜ.indicator (fun x => f x * q x) x‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' x, δ * ((w x : ℝ) * q x) := hnorm.tsum_le_tsum hbound (hwq.mul_left δ)
    _ = δ * ∑' x, (w x : ℝ) * q x := tsum_mul_left
    _ ≤ δ * c := mul_le_mul_of_nonneg_left hcq hδ

-- If `|f| ≤ w` on the states of `S` with `w ≥ R`, then `f q` is summable for every nonnegative
-- `q` vanishing off `S` with `w q` summable: `|f| q ≤ B q + w q` with `B` the sum of `|f|` over
-- the finite truncation `{x ∈ S | w x < R}`.
private theorem summable_mul_of_le {f q : (Fin n → ℕ) → ℝ} {R : ℝ}
    (hfR : ∀ x ∈ S, R ≤ w x → |f x| ≤ 1 * w x) (hq0 : ∀ x, 0 ≤ q x) (hqS : ∀ x ∉ S, q x = 0)
    (hsq : Summable q) (hwq : Summable fun x => (w x : ℝ) * q x)
    (hF : {x | x ∈ S ∧ (w x : ℝ) < R}.Finite) : Summable fun x => f x * q x := by
  set B := ∑ x ∈ hF.toFinset, |f x|
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun y _ => abs_nonneg (f y)
  refine Summable.of_norm_bounded ((hsq.mul_left B).add hwq) fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq0 x), ← add_mul]
  by_cases hS : x ∈ S
  · refine mul_le_mul_of_nonneg_right ?_ (hq0 x)
    by_cases hxR : (w x : ℝ) < R
    · have hfB : |f x| ≤ B :=
        Finset.single_le_sum (f := fun y => |f y|) (fun y _ => abs_nonneg (f y))
          (hF.mem_toFinset.2 ⟨hS, hxR⟩)
      linarith [NNReal.coe_nonneg (w x)]
    · have := hfR x hS (not_lt.1 hxR)
      linarith
  · rw [hqS x hS, mul_zero, mul_zero]

-- Limit points of the polytopes: from elements of the polytopes at levels tending to infinity,
-- a subsequence converges pointwise to a stationary solution, with convergence of the averages
-- of every `f` that is `o(w)`. The values lie in `[0, 1]`, whose product over the countable state
-- space is compact and first countable. The limit satisfies the stationary equation at each state
-- of `S`, which lies in the unentered states of every high enough level; the mass of the limit is
-- `1` because the moment constraint leaves at most `c / R` outside `{w < R}`.
private theorem exists_subseq_tendsto
    (hwfin : ∀ r : ℝ, {x | x ∈ S ∧ (w x : ℝ) < r}.Finite) {c : ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {p : ℕ → (Fin n → ℕ) → ℝ}
    (hp : ∀ k, p k ∈ lpPolytope crn S w c (r k)) :
    ∃ (φ : ℕ → ℕ) (π : (Fin n → ℕ) → ℝ), StrictMono φ ∧ IsStationarySolution crn S π ∧
      ∀ f : (Fin n → ℕ) → ℝ, (∀ ε > 0, ∃ R : ℝ, ∀ x ∈ S, R ≤ w x → |f x| ≤ ε * w x) →
        Tendsto (fun j => ∑' x, f x * p (φ j) x) atTop (𝓝 (∑' x, f x * π x)) := by
  have hp' := fun k => (mem_lpPolytope crn S w c (r k) (p k)).1 (hp k)
  have hp0 : ∀ k x, 0 ≤ p k x := fun k => (hp' k).2.2.1
  have hpS : ∀ k x, ¬ (x ∈ S ∧ (w x : ℝ) < r k) → p k x = 0 := fun k => (hp' k).2.1
  have hpS' : ∀ k, ∀ x ∉ S, p k x = 0 := fun k x hx => hpS k x fun h => hx h.1
  have hsum : ∀ k (g : (Fin n → ℕ) → ℝ), Summable fun x => g x * p k x := fun k g =>
    summable_of_ne_finset_zero (s := (hwfin (r k)).toFinset) fun x hx => by
      rw [hpS k x fun h => hx ((hwfin (r k)).mem_toFinset.2 h), mul_zero]
  have hsp : ∀ k, Summable (p k) := fun k => by simpa using hsum k 1
  have hmass : ∀ k, ∑' x, p k x ≤ 1 := fun k => (hp' k).2.2.2.2.1
  have hmom : ∀ k, ∑' x, (w x : ℝ) * p k x ≤ c := fun k => (hp' k).2.2.2.2.2
  have hle1 : ∀ k x, p k x ≤ 1 := fun k x =>
    ((hsp k).le_tsum x fun y _ => hp0 k y).trans (hmass k)
  have hc0 : 0 ≤ c := (tsum_nonneg fun x => mul_nonneg (w x).2 (hp0 0 x)).trans (hmom 0)
  -- a convergent subsequence
  obtain ⟨π, -, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ : Fin n → ℕ =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq (x := p)
      fun k x _ => ⟨hp0 k x, hle1 k x⟩
  rw [tendsto_pi_nhds] at hlim
  have hlim' : ∀ x, Tendsto (fun j => p (φ j) x) atTop (𝓝 (π x)) := hlim
  have hrφ : Tendsto (fun j => r (φ j)) atTop atTop := hr.comp hφ.tendsto_atTop
  have hfin : ∀ (F : Finset (Fin n → ℕ)) (g : (Fin n → ℕ) → ℝ),
      Tendsto (fun j => ∑ x ∈ F, g x * p (φ j) x) atTop (𝓝 (∑ x ∈ F, g x * π x)) :=
    fun F g => tendsto_finsetSum F fun x _ => (hlim' x).const_mul (g x)
  have hπ0 : ∀ x, 0 ≤ π x := fun x => ge_of_tendsto' (hlim' x) fun j => hp0 _ x
  have hπS : ∀ x ∉ S, π x = 0 := fun x hx => tendsto_nhds_unique (hlim' x)
    (by simp only [hpS' _ x hx]; exact tendsto_const_nhds)
  -- partial sums of the limit
  have hpart : ∀ (g : (Fin n → ℕ) → ℝ) (b : ℝ), (∀ x, 0 ≤ g x) →
      (∀ k, ∑' x, g x * p k x ≤ b) → ∀ F : Finset (Fin n → ℕ), ∑ x ∈ F, g x * π x ≤ b := by
    intro g b hg hb F
    refine le_of_tendsto' (hfin F g) fun j => ?_
    exact ((hsum (φ j) g).sum_le_tsum F fun x _ => mul_nonneg (hg x) (hp0 _ x)).trans (hb _)
  have hsπ : Summable π := summable_of_sum_le hπ0 fun F => by
    simpa using hpart 1 1 (fun _ => zero_le_one) (fun k => by simpa using hmass k) F
  have hwπ : Summable fun x => (w x : ℝ) * π x :=
    summable_of_sum_le (fun x => mul_nonneg (w x).2 (hπ0 x))
      (hpart (fun x => w x) c (fun x => (w x).2) hmom)
  have hcπ : ∑' x, (w x : ℝ) * π x ≤ c :=
    hwπ.tsum_le_of_sum_le (hpart (fun x => w x) c (fun x => (w x).2) hmom)
  have hmass1 : ∑' x, π x ≤ 1 :=
    hsπ.tsum_le_of_sum_le fun F => by
      simpa using hpart 1 1 (fun _ => zero_le_one) (fun k => by simpa using hmass k) F
  -- the mass of the limit is at least `1 - c / R` for every `R > 0`
  have hmassR : ∀ R : ℝ, 0 < R → 1 - c / R ≤ ∑' x, π x := by
    intro R hR
    set F := (hwfin R).toFinset
    have hk : ∀ k, 1 - c / r k - c / R ≤ ∑ x ∈ F, p k x := by
      intro k
      obtain ⟨hsc, hmk⟩ := tsum_indicator_compl_le S w (hp0 k) (hpS' k) (hsum k _) hR
      have hin : ∑' x, {x | x ∈ S ∧ (w x : ℝ) < R}.indicator (p k) x = ∑ x ∈ F, p k x := by
        rw [tsum_eq_sum (s := F) fun x hx =>
          Set.indicator_of_notMem (fun h => hx ((hwfin R).mem_toFinset.2 h)) _]
        exact Finset.sum_congr rfl fun x hx =>
          Set.indicator_of_mem ((hwfin R).mem_toFinset.1 hx) _
      have hsplit : ∑' x, p k x = ∑' x, {x | x ∈ S ∧ (w x : ℝ) < R}.indicator (p k) x +
          ∑' x, {x | x ∈ S ∧ (w x : ℝ) < R}ᶜ.indicator (p k) x := by
        rw [← ((hsp k).indicator _).tsum_add hsc]
        exact tsum_congr fun x => (Set.indicator_self_add_compl_apply _ (p k) x).symm
      have h1 := (hp' k).2.2.2.1
      have h2 : (∑' x, (w x : ℝ) * p k x) / R ≤ c / R := div_le_div_of_nonneg_right (hmom k) hR.le
      linarith
    have hlimR : Tendsto (fun j => 1 - c / r (φ j) - c / R) atTop (𝓝 (1 - 0 - c / R)) :=
      ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hrφ)).sub tendsto_const_nhds)
    have hFπ : 1 - 0 - c / R ≤ ∑ x ∈ F, π x := by
      refine le_of_tendsto_of_tendsto hlimR (by simpa using hfin F 1)
        (Eventually.of_forall fun j => hk (φ j))
    rw [sub_zero] at hFπ
    exact hFπ.trans (hsπ.sum_le_tsum F fun x _ => hπ0 x)
  have hmass2 : 1 ≤ ∑' x, π x := by
    have h1 : Tendsto (fun R : ℝ => 1 - c / R) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := c)).div_atTop tendsto_id)
    refine le_of_tendsto h1 ?_
    filter_upwards [eventually_gt_atTop 0] with R hR using hmassR R hR
  -- the stationary equations
  have hbal : ∀ x ∈ S, π x * ∑ j, crn.propensity j x =
      ∑ j ∈ Finset.univ.filter (fun j => crn.network.prod j ≤ x),
        π (crn.network.unfire j x) * crn.propensity j (crn.network.unfire j x) := by
    intro x hxS
    set R₀ : ℝ := w x + ∑ j, (w (crn.network.unfire j x) : ℝ) + 1
    have hN : ∀ s : ℝ, R₀ < s → x ∈ unenteredStates crn S w s := by
      intro s hs
      have hsum0 : 0 ≤ ∑ j, (w (crn.network.unfire j x) : ℝ) :=
        Finset.sum_nonneg fun j _ => (w _).2
      refine (mem_unenteredStates crn S w s x).2 ⟨hxS, by linarith,
        fun j _ _ hj => absurd hj (not_le.2 ?_)⟩
      have := Finset.single_le_sum (f := fun j => (w (crn.network.unfire j x) : ℝ))
        (fun j _ => (w _).2) (Finset.mem_univ j)
      linarith [NNReal.coe_nonneg (w x)]
    have hev : ∀ᶠ j in atTop, p (φ j) x * ∑ i, crn.propensity i x =
        ∑ i ∈ Finset.univ.filter (fun i => crn.network.prod i ≤ x),
          p (φ j) (crn.network.unfire i x) * crn.propensity i (crn.network.unfire i x) := by
      filter_upwards [hrφ.eventually_gt_atTop R₀] with j hj using (hp' (φ j)).1 x (hN _ hj)
    refine tendsto_nhds_unique ((hlim' x).mul_const _) ?_
    exact (tendsto_finsetSum _ fun i _ => (hlim' _).mul_const _).congr' (hev.mono
      fun j hj => hj.symm)
  refine ⟨φ, π, hφ, ⟨hπ0, hπS, (le_antisymm hmass1 hmass2) ▸ hsπ.hasSum, hbal⟩, ?_⟩
  -- the averages converge: the partial sums over a truncation converge, and the tails are
  -- uniformly small
  intro f hf
  obtain ⟨R₁, hR₁⟩ := hf 1 one_pos
  have hfπ : Summable fun x => f x * π x :=
    summable_mul_of_le S w hR₁ hπ0 hπS hsπ hwπ (hwfin R₁)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set δ := ε / (4 * (c + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδc : δ * c < ε / 4 := by
    rw [hδ, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨R, hR⟩ := hf δ hδ0
  set F := (hwfin R).toFinset
  have hπt := abs_tsum_sub_sum_le S w hδ0.le hR hπ0 hπS hfπ hwπ hcπ (hwfin R)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hfin F f) (ε / 2) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have hpt := abs_tsum_sub_sum_le S w hδ0.le hR (hp0 (φ j)) (hpS' (φ j)) (hsum (φ j) f)
    (hsum (φ j) _) (hmom (φ j)) (hwfin R)
  have hj' := hN j hj
  rw [Real.dist_eq] at hj' ⊢
  obtain ⟨h1, h2⟩ := abs_le.1 hpt
  obtain ⟨h3, h4⟩ := abs_le.1 hπt
  obtain ⟨h5, h6⟩ := abs_lt.1 hj'
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-! ### Convergence of the bounds -/

-- If `f` is `o(w)` and every stationary solution has `⟨w⟩ ≤ c`, the lower bounds converge to the
-- infimum of `⟨f⟩` over the stationary solutions. Above the infimum: a stationary solution with a
-- smaller average, through the bound with the tail term `c δ` for small `δ`. Below it: otherwise
-- polytope elements with averages below a fixed level at levels tending to infinity would have a
-- stationary limit point with average below that level.
private theorem tendsto_lpLowerBound
    (hwfin : ∀ r : ℝ, {x | x ∈ S ∧ (w x : ℝ) < r}.Finite) (c : ℝ)
    (hc : ∀ π, IsStationarySolution crn S π →
      Summable (fun x => (w x : ℝ) * π x) ∧ ∑' x, (w x : ℝ) * π x ≤ c)
    {f : (Fin n → ℕ) → ℝ} (hf : ∀ ε > 0, ∃ R : ℝ, ∀ x ∈ S, R ≤ w x → |f x| ≤ ε * w x) :
    Tendsto (fun r => lpLowerBound crn S w c f r) atTop
      (𝓝 (⨅ (π) (_ : IsStationarySolution crn S π), ((∑' x, f x * π x : ℝ) : EReal))) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · by_contra hne
    rw [not_eventually] at hne
    obtain ⟨a', haa', ha'L⟩ := EReal.lt_iff_exists_real_btwn.1 ha
    choose r hr using fun k : ℕ => frequently_atTop.1 hne ((k : ℝ) + 1)
    have hex : ∀ k, ∃ p ∈ lpPolytope crn S w c (r k),
        ((∑' x, f x * p x : ℝ) : EReal) < a' := by
      intro k
      have hle : lpLowerBound crn S w c f (r k) < a' := (not_lt.1 (hr k).2).trans_lt haa'
      rw [lpLowerBound_eq, sInf_lt_iff] at hle
      obtain ⟨v, ⟨p, hp, rfl⟩, hv⟩ := hle
      exact ⟨p, hp, hv⟩
    choose p hp hpv using hex
    have hrt : Tendsto r atTop atTop :=
      tendsto_atTop_mono (fun k => by linarith [(hr k).1]) tendsto_natCast_atTop_atTop
    obtain ⟨φ, π, -, hπ, hconv⟩ := exists_subseq_tendsto crn S w hwfin hrt hp
    have hle : ∑' x, f x * π x ≤ a' :=
      le_of_tendsto' (hconv f hf) fun j => (EReal.coe_lt_coe_iff.1 (hpv (φ j))).le
    have hlt : (a' : EReal) < ((∑' x, f x * π x : ℝ) : EReal) :=
      ha'L.trans_le (iInf₂_le π hπ)
    exact absurd (EReal.coe_lt_coe_iff.1 hlt) (not_lt.2 hle)
  · obtain ⟨π, hπ, hπb⟩ : ∃ π, IsStationarySolution crn S π ∧
        ((∑' x, f x * π x : ℝ) : EReal) < b := by
      simpa only [iInf_lt_iff, exists_prop] using hb
    obtain ⟨b', hb'1, hb'2⟩ := EReal.lt_iff_exists_real_btwn.1 hπb
    have hsb := EReal.coe_lt_coe_iff.1 hb'1
    obtain ⟨hwπ, hcπ⟩ := hc π hπ
    have hc0 : 0 ≤ c := (tsum_nonneg fun x => mul_nonneg (w x).2 (hπ.1 x)).trans hcπ
    obtain ⟨R₁, hR₁⟩ := hf 1 one_pos
    have hfπ : Summable fun x => f x * π x :=
      summable_mul_of_le S w hR₁ hπ.1 hπ.2.1 hπ.2.2.1.summable hwπ (hwfin R₁)
    set δ := (b' - ∑' x, f x * π x) / (2 * (c + 1)) with hδ
    have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
    have hcδ : c * δ < b' - ∑' x, f x * π x := by
      rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨R, hR⟩ := hf δ hδ0
    filter_upwards [eventually_ge_atTop (max R 1)] with r hr
    have hr0 : 0 < r := lt_of_lt_of_le one_pos ((le_max_right R 1).trans hr)
    have hbd := ((((lp_bounds_of_moment_bound crn S w c hc hπ hr0).2.2 f).2 hfπ).2.2 δ hδ0.le
      fun x hx hrx => hR x hx (((le_max_left R 1).trans hr).trans hrx)).1
    refine lt_of_le_of_lt hbd (lt_trans ?_ hb'2)
    exact EReal.coe_lt_coe_iff.2 (by linarith)

-- The upper bounds converge to the supremum, by the mirror argument.
private theorem tendsto_lpUpperBound
    (hwfin : ∀ r : ℝ, {x | x ∈ S ∧ (w x : ℝ) < r}.Finite) (c : ℝ)
    (hc : ∀ π, IsStationarySolution crn S π →
      Summable (fun x => (w x : ℝ) * π x) ∧ ∑' x, (w x : ℝ) * π x ≤ c)
    {f : (Fin n → ℕ) → ℝ} (hf : ∀ ε > 0, ∃ R : ℝ, ∀ x ∈ S, R ≤ w x → |f x| ≤ ε * w x) :
    Tendsto (fun r => lpUpperBound crn S w c f r) atTop
      (𝓝 (⨆ (π) (_ : IsStationarySolution crn S π), ((∑' x, f x * π x : ℝ) : EReal))) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨π, hπ, hπa⟩ : ∃ π, IsStationarySolution crn S π ∧
        a < ((∑' x, f x * π x : ℝ) : EReal) := by
      simpa only [lt_iSup_iff, exists_prop] using ha
    obtain ⟨a', ha'1, ha'2⟩ := EReal.lt_iff_exists_real_btwn.1 hπa
    have has := EReal.coe_lt_coe_iff.1 ha'2
    obtain ⟨hwπ, hcπ⟩ := hc π hπ
    have hc0 : 0 ≤ c := (tsum_nonneg fun x => mul_nonneg (w x).2 (hπ.1 x)).trans hcπ
    obtain ⟨R₁, hR₁⟩ := hf 1 one_pos
    have hfπ : Summable fun x => f x * π x :=
      summable_mul_of_le S w hR₁ hπ.1 hπ.2.1 hπ.2.2.1.summable hwπ (hwfin R₁)
    set δ := (∑' x, f x * π x - a') / (2 * (c + 1)) with hδ
    have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
    have hcδ : c * δ < ∑' x, f x * π x - a' := by
      rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨R, hR⟩ := hf δ hδ0
    filter_upwards [eventually_ge_atTop (max R 1)] with r hr
    have hr0 : 0 < r := lt_of_lt_of_le one_pos ((le_max_right R 1).trans hr)
    have hbd := ((((lp_bounds_of_moment_bound crn S w c hc hπ hr0).2.2 f).2 hfπ).2.2 δ hδ0.le
      fun x hx hrx => hR x hx (((le_max_left R 1).trans hr).trans hrx)).2
    refine lt_of_lt_of_le (lt_trans ha'1 ?_) hbd
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  · by_contra hne
    rw [not_eventually] at hne
    obtain ⟨b', hUb', hb'b⟩ := EReal.lt_iff_exists_real_btwn.1 hb
    choose r hr using fun k : ℕ => frequently_atTop.1 hne ((k : ℝ) + 1)
    have hex : ∀ k, ∃ p ∈ lpPolytope crn S w c (r k),
        (b' : EReal) < ((∑' x, f x * p x : ℝ) : EReal) := by
      intro k
      have hle : (b' : EReal) < lpUpperBound crn S w c f (r k) :=
        hb'b.trans_le (not_lt.1 (hr k).2)
      rw [lpUpperBound_eq, lt_sSup_iff] at hle
      obtain ⟨v, ⟨p, hp, rfl⟩, hv⟩ := hle
      exact ⟨p, hp, hv⟩
    choose p hp hpv using hex
    have hrt : Tendsto r atTop atTop :=
      tendsto_atTop_mono (fun k => by linarith [(hr k).1]) tendsto_natCast_atTop_atTop
    obtain ⟨φ, π, -, hπ, hconv⟩ := exists_subseq_tendsto crn S w hwfin hrt hp
    have hle : b' ≤ ∑' x, f x * π x :=
      ge_of_tendsto' (hconv f hf) fun j => (EReal.coe_lt_coe_iff.1 (hpv (φ j))).le
    have hlt : ((∑' x, f x * π x : ℝ) : EReal) < b' :=
      (le_iSup₂ (f := fun π (_ : IsStationarySolution crn S π) =>
        ((∑' x, f x * π x : ℝ) : EReal)) π hπ).trans_lt hUb'
    exact absurd (EReal.coe_lt_coe_iff.1 hlt) (not_lt.2 hle)

/-- **Convergence of the linear-programming bounds of a stochastic reaction network.** For a
stochastic reaction network on a state space $\mathcal S \subseteq \mathbb N^n$, a weight
$w : \mathcal S \to [0, \infty)$ with finite sublevel sets $\{x \in \mathcal S : w(x) < r\}$ and
a constant $c$, assume that every stationary solution $\pi$ of the chemical master equation
satisfies $\langle w\rangle_\pi \le c$, and let $\mathcal P$ be the set of stationary solutions,
$\mathcal P^r$ the linear-programming polytopes and $l_f^r$, $u_f^r$ the lower and upper
linear-programming bounds of the average of a function $f$ on the states, with
$\langle f\rangle_\pi = \sum_x f(x) \pi(x)$. Then:

* if $\sup_{x \in \mathcal S,\, w(x) \ge r} |f(x)| / w(x) \to 0$ as $r \to \infty$, then $f$ is
  $\pi$-integrable for every $\pi \in \mathcal P$, $l_f^r \to \inf_{\pi \in \mathcal P}
  \langle f\rangle_\pi$ and $u_f^r \to \sup_{\pi \in \mathcal P} \langle f\rangle_\pi$ as
  $r \to \infty$;
* if moreover $\mathcal P = \{\pi\}$, then $l_f^r$ and $u_f^r$ both converge to
  $\langle f\rangle_\pi$ for every such $f$, and for all levels $r_k \to \infty$ and feasible
  points $\pi^{r_k} \in \mathcal P^{r_k}$ (for all large $k$),
  $\langle g\rangle_{\pi^{r_k}} \to \langle g\rangle_\pi$ as $k \to \infty$ for every bounded
  function $g$ on the states.

The bounds and the infimum and supremum are extended real numbers. Reading the condition on $f$
as the existence, for every $\varepsilon > 0$, of an $R$ with $|f(x)| \le \varepsilon w(x)$ for
every $x \in \mathcal S$ with $w(x) \ge R$, and reading the weak$^*$ convergence of a feasible
sequence $\pi^{r_k}$ to $\pi$ as the convergence of its averages of every bounded function, is
introduced here.

Source: as stated on the repository page
[Linear-programming bounds on stationary averages of the chemical master equation](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/mathematical-programming-bounds-for-the-cme/lp-bounds-on-stationary-averages-of-the-cme.md),
which credits J. Kuntz, P. Thomas, G.-B. Stan and M. Barahona, *Bounding the stationary
distributions of the chemical master equation via mathematical programming*, The Journal of
Chemical Physics 151 (2019), 034109, with locators from its [preprint version, arXiv:1702.05468
(Theorem 15, Corollary 17)][kuntzBoundingStationaryDistributions] (not read; unverified). -/
theorem convergence_of_lp_bounds
    (hwfin : ∀ r : ℝ, {x | x ∈ S ∧ (w x : ℝ) < r}.Finite) (c : ℝ)
    (hc : ∀ π, IsStationarySolution crn S π →
      Summable (fun x => (w x : ℝ) * π x) ∧ ∑' x, (w x : ℝ) * π x ≤ c) :
    (∀ f : (Fin n → ℕ) → ℝ, (∀ ε > 0, ∃ R : ℝ, ∀ x ∈ S, R ≤ w x → |f x| ≤ ε * w x) →
      (∀ π, IsStationarySolution crn S π → Summable fun x => f x * π x) ∧
      Tendsto (fun r => lpLowerBound crn S w c f r) atTop
        (𝓝 (⨅ (π) (_ : IsStationarySolution crn S π), ((∑' x, f x * π x : ℝ) : EReal))) ∧
      Tendsto (fun r => lpUpperBound crn S w c f r) atTop
        (𝓝 (⨆ (π) (_ : IsStationarySolution crn S π), ((∑' x, f x * π x : ℝ) : EReal)))) ∧
    ∀ π, IsStationarySolution crn S π → (∀ π', IsStationarySolution crn S π' → π' = π) →
      (∀ f : (Fin n → ℕ) → ℝ, (∀ ε > 0, ∃ R : ℝ, ∀ x ∈ S, R ≤ w x → |f x| ≤ ε * w x) →
        Tendsto (fun r => lpLowerBound crn S w c f r) atTop
          (𝓝 ((∑' x, f x * π x : ℝ) : EReal)) ∧
        Tendsto (fun r => lpUpperBound crn S w c f r) atTop
          (𝓝 ((∑' x, f x * π x : ℝ) : EReal))) ∧
      ∀ (r : ℕ → ℝ) (p : ℕ → (Fin n → ℕ) → ℝ), Tendsto r atTop atTop →
        (∀ᶠ k in atTop, p k ∈ lpPolytope crn S w c (r k)) →
        ∀ g : (Fin n → ℕ) → ℝ, (∃ B, ∀ x, |g x| ≤ B) →
          Tendsto (fun k => ∑' x, g x * p k x) atTop (𝓝 (∑' x, g x * π x)) := by
  have hsumm : ∀ f : (Fin n → ℕ) → ℝ, (∀ ε > 0, ∃ R : ℝ, ∀ x ∈ S, R ≤ w x → |f x| ≤ ε * w x) →
      ∀ π, IsStationarySolution crn S π → Summable fun x => f x * π x := by
    intro f hf π hπ
    obtain ⟨R₁, hR₁⟩ := hf 1 one_pos
    exact summable_mul_of_le S w hR₁ hπ.1 hπ.2.1 hπ.2.2.1.summable (hc π hπ).1 (hwfin R₁)
  have hpart1 := fun f hf => (⟨hsumm f hf, tendsto_lpLowerBound crn S w hwfin c hc hf,
    tendsto_lpUpperBound crn S w hwfin c hc hf⟩ : _ ∧ _ ∧ _)
  refine ⟨hpart1, fun π hπ huniq => ?_⟩
  have hinf : ∀ f : (Fin n → ℕ) → ℝ,
      (⨅ (π') (_ : IsStationarySolution crn S π'), ((∑' x, f x * π' x : ℝ) : EReal)) =
        ((∑' x, f x * π x : ℝ) : EReal) := fun f =>
    le_antisymm (iInf₂_le π hπ) (le_iInf₂ fun π' hπ' => by rw [huniq π' hπ'])
  have hsup : ∀ f : (Fin n → ℕ) → ℝ,
      (⨆ (π') (_ : IsStationarySolution crn S π'), ((∑' x, f x * π' x : ℝ) : EReal)) =
        ((∑' x, f x * π x : ℝ) : EReal) := fun f =>
    le_antisymm (iSup₂_le fun π' hπ' => by rw [huniq π' hπ'])
      (le_iSup₂ (f := fun π' (_ : IsStationarySolution crn S π') =>
        ((∑' x, f x * π' x : ℝ) : EReal)) π hπ)
  have hconv : ∀ f : (Fin n → ℕ) → ℝ,
      (∀ ε > 0, ∃ R : ℝ, ∀ x ∈ S, R ≤ w x → |f x| ≤ ε * w x) →
      Tendsto (fun r => lpLowerBound crn S w c f r) atTop
          (𝓝 ((∑' x, f x * π x : ℝ) : EReal)) ∧
        Tendsto (fun r => lpUpperBound crn S w c f r) atTop
          (𝓝 ((∑' x, f x * π x : ℝ) : EReal)) := fun f hf => by
    have h1 := (hpart1 f hf).2.1
    have h2 := (hpart1 f hf).2.2
    rw [hinf f] at h1
    rw [hsup f] at h2
    exact ⟨h1, h2⟩
  refine ⟨hconv, fun r p hr hp g ⟨B, hB⟩ => ?_⟩
  -- a bounded function is `o(w)`
  have hg : ∀ ε > 0, ∃ R : ℝ, ∀ x ∈ S, R ≤ w x → |g x| ≤ ε * w x := by
    intro ε hε
    refine ⟨B / ε, fun x _ hx => ?_⟩
    rw [div_le_iff₀ hε] at hx
    linarith [hB x]
  obtain ⟨hl, hu⟩ := hconv g hg
  have hsq : Tendsto (fun k => ((∑' x, g x * p k x : ℝ) : EReal)) atTop
      (𝓝 ((∑' x, g x * π x : ℝ) : EReal)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl.comp hr) (hu.comp hr)
      (hp.mono fun k hk => by
        rw [Function.comp_apply, lpLowerBound_eq]; exact sInf_le ⟨p k, hk, rfl⟩)
      (hp.mono fun k hk => by
        rw [Function.comp_apply, lpUpperBound_eq]; exact le_sSup ⟨p k, hk, rfl⟩)
  exact EReal.tendsto_coe.1 hsq

end Domains.Biology.Dynamics.ChemicalMasterLinearProgrammingBounds
