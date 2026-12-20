/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.KellyAllocation
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.Order.Compact

/-!
# Kelly competitive equilibria exist, and are unique under strictly concave utilities

In Kelly's mechanism, users bid for a resource of positive capacity, the price is total bids
divided by capacity, and each user receives its bid divided by the price. At a price-taking
competitive equilibrium, every user's bid maximizes its payoff at the market-clearing price,
treated as fixed. Every such equilibrium allocates the resource socially optimally
(`Model.isSocialOptimum_of_isPriceTakingEquilibrium` in `KellyAllocation`). This file proves
that, for admissible utilities and at least one user, a price-taking competitive equilibrium
exists, and that it is unique when the utilities are strictly concave.

## Main results

* `Model.exists_isPriceTakingEquilibrium_and_unique`: for admissible utilities and at least one
  user, a price-taking competitive equilibrium exists, and it is unique when the utilities are
  moreover strictly concave.

The other declarations are private lemmas.

## Implementation notes

Existence follows the source's route through the social optimization problem. A social optimum
`d` exists on the compact feasible set and uses the whole capacity, as utilities are strictly
increasing. Moving a small amount `t` from a user `i` with `d i > 0` to another user `j` does not
raise welfare, and letting `t → 0` compares the derivatives: the right derivative of the utility
of `j` at `d j` is at most the derivative of the utility of `i` at `d i`. Users with a positive
share therefore have the same marginal utility `μ > 0`, and users with no share have marginal
utility at most `μ` at `0`. The bids `μ d i` clear the market at price `μ`, and the tangent-line
inequality of concave utilities shows that each bid maximizes the user's payoff at that price.
Derivatives are taken within `[0, ∞)`, as in the definition of an admissible utility.

For uniqueness, every equilibrium allocation is a social optimum, which strict concavity makes
unique. At an equilibrium, a user with a positive share maximizes `U(x) - p x` over `x ≥ 0` at
an interior point, so the price `p` is that user's marginal utility at its share; it is
therefore the same at every equilibrium, and so are the bids, which are the price times the
shares.

## References

* R. Johari, "The Price of Anarchy and the Design of Scalable Resource Allocation Mechanisms", in
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press (2007), Chapter 21, pp. 543–568, doi:10.1017/CBO9780511800481.023
  (published version, not read); read as posted by R. Johari, with its numbering: Section 1.1,
  Assumption 1 and the remark that strictly concave utilities give a unique social optimum, and
  Section 1.1.1, Theorem 1.1 and its proof.
* F. P. Kelly, "Charging and rate control for elastic traffic", *European Transactions on
  Telecommunications* 8(1) (1997), 33–37, doi:10.1002/ett.4460080106 (not read).
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.Kelly

open Finset Set Filter Topology
open scoped NNReal

variable {ι : Type*} [Fintype ι]

namespace Model

variable (G : Model ι)

private theorem welfare_eq_sum (d : ι → ℝ) : G.welfare d = ∑ i, G.utility i (d i) := rfl

private theorem isCompact_setOf_isFeasible : IsCompact {d : ι → ℝ | G.IsFeasible d} := by
  have hsub : {d : ι → ℝ | G.IsFeasible d} ⊆ Icc 0 (fun _ => G.capacity) := by
    intro d hd
    refine ⟨fun i => hd.1 i, fun i => ?_⟩
    calc d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => hd.1 j) (Finset.mem_univ i)
      _ ≤ G.capacity := hd.2
  refine isCompact_Icc.of_isClosed_subset ?_ hsub
  have h1 : IsClosed {d : ι → ℝ | ∀ i, 0 ≤ d i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {d : ι → ℝ | ∑ i, d i ≤ G.capacity} :=
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

private theorem exists_isSocialOptimum (hU : ∀ i, IsAdmissibleUtility (G.utility i)) :
    ∃ d, G.IsSocialOptimum d := by
  have hcont : ContinuousOn G.welfare {d : ι → ℝ | G.IsFeasible d} := by
    have hW : G.welfare = fun d => ∑ i, G.utility i (d i) := rfl
    rw [hW]
    exact continuousOn_finsetSum _ fun i _ =>
      (hU i).2.2.continuousOn.comp (continuous_apply i).continuousOn fun d hd => hd.1 i
  have hne : ({d : ι → ℝ | G.IsFeasible d}).Nonempty :=
    ⟨0, fun _ => le_rfl, by simp [G.capacity_pos.le]⟩
  obtain ⟨d, hd, hmax⟩ := G.isCompact_setOf_isFeasible.exists_isMaxOn hne hcont
  exact ⟨d, hd, fun d' hd' => isMaxOn_iff.mp hmax d' hd'⟩

private theorem sum_update_sub [DecidableEq ι] (d : ι → ℝ) (i : ι) (y : ℝ) (g : ι → ℝ → ℝ) :
    ∑ k, g k (Function.update d i y k) - ∑ k, g k (d k) = g i y - g i (d i) := by
  rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i]
  · simp
  · intro k hk
    simp [Function.update_of_ne hk]

private theorem sum_update_update_sub [DecidableEq ι] {i j : ι} (hij : i ≠ j) (d : ι → ℝ)
    (x y : ℝ) (g : ι → ℝ → ℝ) :
    ∑ k, g k (Function.update (Function.update d i x) j y k) - ∑ k, g k (d k) =
      (g i x - g i (d i)) + (g j y - g j (d j)) := by
  have h1 := sum_update_sub (Function.update d i x) j y g
  have h2 := sum_update_sub d i x g
  rw [Function.update_of_ne hij.symm] at h1
  linarith

-- The tangent-line inequality of an admissible utility, with its derivative within `[0, ∞)`.
private theorem le_add_derivWithin_mul_sub {u : ℝ → ℝ} (hu : IsAdmissibleUtility u) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : u y ≤ u x + derivWithin u (Ici 0) x * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have h := hu.1.slope_le_derivWithin hx hy hxy (hu.2.2 x hx)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxy)] at h
    linarith
  · simp
  · have h := hu.1.derivWithin_le_slope hy hx hxy (hu.2.2 x hx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at h
    linarith

private theorem derivWithin_pos {u : ℝ → ℝ} (hu : IsAdmissibleUtility u) {x : ℝ} (hx : 0 ≤ x) :
    0 < derivWithin u (Ici 0) x := by
  have hy : (0 : ℝ) ≤ x + 1 := by linarith
  have h := hu.1.slope_le_derivWithin hx hy (by linarith) (hu.2.2 x hx)
  have hlt : u x < u (x + 1) := hu.2.1 hx hy (by linarith)
  rw [slope_def_field, show x + 1 - x = 1 by ring, div_one] at h
  linarith

-- At a social optimum, moving resource from a user with a positive share to another user does
-- not raise welfare, so the second user's marginal utility is at most the first one's.
private theorem derivWithin_le_of_isSocialOptimum
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) {d : ι → ℝ} (hd : G.IsSocialOptimum d)
    {i j : ι} (hij : i ≠ j) (hi : 0 < d i) :
    derivWithin (G.utility j) (Ici 0) (d j) ≤ derivWithin (G.utility i) (Ici 0) (d i) := by
  classical
  have hdj : 0 ≤ d j := hd.1.1 j
  have hHj : HasDerivWithinAt (G.utility j) (derivWithin (G.utility j) (Ici 0) (d j)) (Ici 0)
      (d j) := ((hU j).2.2 (d j) hdj).hasDerivWithinAt
  have hHi : HasDerivAt (G.utility i) (derivWithin (G.utility i) (Ici 0) (d i)) (d i) :=
    ((hU i).2.2 (d i) hi.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hi)
  -- the slopes to the right of `d j` and to the left of `d i` converge to the derivatives
  have hA : Tendsto (fun t => slope (G.utility j) (d j) (d j + t)) (𝓝[>] 0)
      (𝓝 (derivWithin (G.utility j) (Ici 0) (d j))) := by
    have h1 : Tendsto (fun t : ℝ => d j + t) (𝓝[>] 0) (𝓝[Ici 0 \ {d j}] (d j)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h : Tendsto (fun t : ℝ => d j + t) (𝓝 0) (𝓝 (d j + 0)) :=
          tendsto_const_nhds.add tendsto_id
        rw [add_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        refine ⟨?_, ?_⟩
        · change 0 ≤ d j + t
          linarith
        · change d j + t ≠ d j
          intro h
          linarith
    exact (hasDerivWithinAt_iff_tendsto_slope.mp hHj).comp h1
  have hB : Tendsto (fun t => slope (G.utility i) (d i) (d i - t)) (𝓝[>] 0)
      (𝓝 (derivWithin (G.utility i) (Ici 0) (d i))) := by
    have h1 : Tendsto (fun t : ℝ => d i - t) (𝓝[>] 0) (𝓝[≠] (d i)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h : Tendsto (fun t : ℝ => d i - t) (𝓝 0) (𝓝 (d i - 0)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        change d i - t ≠ d i
        intro h
        linarith
    exact (hasDerivAt_iff_tendsto_slope.mp hHi).comp h1
  -- for small `t > 0`, moving `t` from `i` to `j` keeps the allocation feasible
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      slope (G.utility j) (d j) (d j + t) ≤ slope (G.utility i) (d i) (d i - t) := by
    filter_upwards [Ioo_mem_nhdsGT hi] with t ht
    obtain ⟨ht0, hti⟩ := ht
    set d' := Function.update (Function.update d i (d i - t)) j (d j + t) with hd'
    have hsum := sum_update_update_sub hij d (d i - t) (d j + t) (fun _ x => x)
    have hfeas : G.IsFeasible d' := by
      refine ⟨fun k => ?_, ?_⟩
      · by_cases hkj : k = j
        · subst hkj
          simp only [hd', Function.update_self]
          linarith
        · by_cases hki : k = i
          · subst hki
            simp only [hd', Function.update_of_ne hkj, Function.update_self]
            linarith
          · simp only [hd', Function.update_of_ne hkj, Function.update_of_ne hki]
            exact hd.1.1 k
      · have h := hd.1.2
        linarith
    have hW := hd.2 d' hfeas
    rw [welfare_eq_sum, welfare_eq_sum] at hW
    have hdiff := sum_update_update_sub hij d (d i - t) (d j + t) G.utility
    rw [slope_def_field, slope_def_field, show d j + t - d j = t by ring,
      show d i - t - d i = -t by ring, div_neg, ← neg_div]
    exact (div_le_div_iff_of_pos_right ht0).mpr (by linarith)
  exact le_of_tendsto_of_tendsto hA hB hev

-- With strictly concave utilities, a social optimum is unique.
private theorem eq_of_isSocialOptimum (hU : ∀ i, IsAdmissibleUtility (G.utility i))
    (hstrict : ∀ i, StrictConcaveOn ℝ (Ici 0) (G.utility i)) {d d' : ι → ℝ}
    (hd : G.IsSocialOptimum d) (hd' : G.IsSocialOptimum d') : d = d' := by
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ d' i := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hne (funext h)
  set m : ι → ℝ := fun k => (1 / 2 : ℝ) * d k + (1 / 2 : ℝ) * d' k with hmdef
  have hm : G.IsFeasible m := by
    refine ⟨fun k => ?_, ?_⟩
    · have := hd.1.1 k
      have := hd'.1.1 k
      simp only [hmdef]
      positivity
    · have h1 := hd.1.2
      have h2 := hd'.1.2
      simp only [hmdef, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
  have heqW : G.welfare d = G.welfare d' := le_antisymm (hd'.2 d hd.1) (hd.2 d' hd'.1)
  have hlt : (1 / 2 : ℝ) * G.welfare d + (1 / 2 : ℝ) * G.welfare d' < G.welfare m := by
    rw [welfare_eq_sum, welfare_eq_sum, welfare_eq_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · have h := (hU k).1.2 (hd.1.1 k) (hd'.1.1 k) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa only [smul_eq_mul, hmdef] using h
    · have h := (hstrict i).2 (hd.1.1 i) (hd'.1.1 i) hi (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simpa only [smul_eq_mul, hmdef] using h
  have hle := hd.2 m hm
  linarith

-- At a price-taking equilibrium, the price is the marginal utility of any user with a positive
-- share at its share.
private theorem price_eq_derivWithin (hU : ∀ i, IsAdmissibleUtility (G.utility i))
    {b : ι → ℝ≥0} (hb : G.IsPriceTakingEquilibrium b) {k : ι} (hk : 0 < G.allocation b k) :
    G.price b = derivWithin (G.utility k) (Ici 0) (G.allocation b k) := by
  set p := G.price b with hpdef
  set a := G.allocation b k with hadef
  have hp : 0 < p := hb.1
  have hbk : (b k : ℝ) = p * a := by
    rw [hadef, G.allocation_eq_bid_div_price b k, ← hpdef]
    field_simp
  have hmax : IsLocalMax (fun x => G.utility k x - p * x) a := by
    filter_upwards [Ioi_mem_nhds hk] with x (hx : 0 < x)
    have h := hb.2 k ⟨p * x, mul_nonneg hp.le hx.le⟩
    change G.utility k (p * x / p) - p * x ≤ G.utility k a - (b k : ℝ) at h
    rw [mul_div_cancel_left₀ _ hp.ne', hbk] at h
    exact h
  have hderiv : HasDerivAt (fun x => G.utility k x - p * x)
      (derivWithin (G.utility k) (Ici 0) a - p * 1) a :=
    (((hU k).2.2 a hk.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hk)).sub
      ((hasDerivAt_id a).const_mul p)
  have h0 := hmax.hasDerivAt_eq_zero hderiv
  linarith

/-- **Kelly competitive equilibria exist, and are unique under strictly concave utilities.** In
Kelly's mechanism for a resource of capacity $C > 0$ shared by a nonempty finite set of users
with admissible utilities $U_i$, a price-taking competitive equilibrium exists. If moreover every
$U_i$ is strictly concave on $[0, \infty)$, any two price-taking competitive equilibria are
equal.

Here a utility is admissible if it is concave, strictly increasing and differentiable on
$[0, \infty)$, with the derivative at $0$ taken from the right. Users submit bids $w_i \ge 0$;
the price is $p = \sum_i w_i / C$, and user $i$ receives $w_i / p$. A price-taking competitive
equilibrium is a bid vector $w$ with $p > 0$ at which every bid $w_i$ maximizes
$U_i(v / p) - v$ over $v \ge 0$, with the price $p$ held fixed.

Source's version: the source writes an equilibrium as bids $w$ with the price $\mu > 0$ and the
allocation $d_i = w_i / \mu$. It proves existence by characterizing equilibria through the
first-order conditions $U_i'(d_i) = \mu$ when $d_i > 0$, $U_i'(0) \le \mu$ when $d_i = 0$, and
$\sum_i d_i = C$, the optimality conditions of the social problem.

Source: Theorem 1.1 of R. Johari, "The Price of Anarchy and the Design of Scalable Resource
Allocation Mechanisms", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.),
*Algorithmic Game Theory*, Cambridge University Press (2007), Chapter 21, pp. 543–568,
doi:10.1017/CBO9780511800481.023 (published version, not read), read as posted by R. Johari,
with its numbering (Section 1.1.1), for existence, which is stated there for $R$ users with
utilities that are concave, strictly increasing and continuous on $[0, \infty)$ and
continuously differentiable on $(0, \infty)$ with a finite right derivative at $0$
(Assumption 1 in Section 1.1). Uniqueness is derived here, from the remark in Section 1.1 that
strictly concave utilities give a unique social optimum.

Source: F. P. Kelly, "Charging and rate control for elastic traffic", *European Transactions on
Telecommunications* 8(1) (1997), 33–37, doi:10.1002/ett.4460080106 (published version not read),
read as posted by F. P. Kelly with the appended "Correction to published version" by R. Johari and
F. P. Kelly, whose revised Theorem 2 (Section 4) states, for a network of resources with utilities
that are increasing, strictly concave and continuously differentiable on $[0, \infty)$ (Section 2),
that equilibrium charges and rates exist and are unique; the source does not state existence for
utilities that are only concave. -/
theorem exists_isPriceTakingEquilibrium_and_unique [Nonempty ι]
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) :
    (∃ b, G.IsPriceTakingEquilibrium b) ∧
      ((∀ i, StrictConcaveOn ℝ (Ici 0) (G.utility i)) →
        ∀ b b', G.IsPriceTakingEquilibrium b → G.IsPriceTakingEquilibrium b' → b = b') := by
  classical
  refine ⟨?_, fun hstrict b b' hb hb' => ?_⟩
  · obtain ⟨d, hd⟩ := G.exists_isSocialOptimum hU
    have hC := G.capacity_pos
    -- the optimum uses the whole capacity
    have hsum : ∑ i, d i = G.capacity := by
      by_contra hne
      have hlt : ∑ i, d i < G.capacity := lt_of_le_of_ne hd.1.2 hne
      obtain ⟨i0⟩ := ‹Nonempty ι›
      set ε := G.capacity - ∑ i, d i with hεdef
      have hε : 0 < ε := sub_pos.mpr hlt
      have hs := sum_update_sub d i0 (d i0 + ε) (fun _ x => x)
      have hfeas : G.IsFeasible (Function.update d i0 (d i0 + ε)) := by
        refine ⟨fun k => ?_, ?_⟩
        · by_cases hk : k = i0
          · subst hk
            simp only [Function.update_self]
            linarith [hd.1.1 k]
          · simp only [Function.update_of_ne hk]
            exact hd.1.1 k
        · linarith
      have hW := hd.2 _ hfeas
      rw [welfare_eq_sum, welfare_eq_sum] at hW
      have hdiff := sum_update_sub d i0 (d i0 + ε) G.utility
      have hinc : G.utility i0 (d i0) < G.utility i0 (d i0 + ε) :=
        (hU i0).2.1 (hd.1.1 i0) (show (0 : ℝ) ≤ d i0 + ε by linarith [hd.1.1 i0]) (by linarith)
      linarith
    -- a user with a positive share
    obtain ⟨k, hk⟩ : ∃ k, 0 < d k := by
      by_contra h
      simp only [not_exists, not_lt] at h
      have : ∑ i, d i ≤ 0 := Finset.sum_nonpos fun i _ => h i
      linarith
    set μ := derivWithin (G.utility k) (Ici 0) (d k) with hμdef
    have hμ : 0 < μ := derivWithin_pos (hU k) (hd.1.1 k)
    -- the first-order conditions
    have hle : ∀ i, derivWithin (G.utility i) (Ici 0) (d i) ≤ μ := by
      intro i
      by_cases hik : i = k
      · subst hik
        exact le_rfl
      · exact G.derivWithin_le_of_isSocialOptimum hU hd (Ne.symm hik) hk
    have heq : ∀ i, 0 < d i → derivWithin (G.utility i) (Ici 0) (d i) = μ := by
      intro i hi
      refine le_antisymm (hle i) ?_
      by_cases hik : i = k
      · subst hik
        exact le_rfl
      · exact G.derivWithin_le_of_isSocialOptimum hU hd hik hi
    -- the bids `μ d i` clear the market at price `μ`
    let b : ι → ℝ≥0 := fun i => ⟨μ * d i, mul_nonneg hμ.le (hd.1.1 i)⟩
    have hbcoe : ∀ i, (b i : ℝ) = μ * d i := fun i => rfl
    have htot : totalBid b = μ * G.capacity := by
      simp only [totalBid, hbcoe, ← Finset.mul_sum, hsum]
    have hprice : G.price b = μ := by
      rw [price, htot, mul_div_cancel_right₀ _ hC.ne']
    have halloc : ∀ i, G.allocation b i = d i := by
      intro i
      rw [allocation, hbcoe, htot]
      field_simp
    refine ⟨b, hprice ▸ hμ, fun i w => ?_⟩
    rw [payoff, hprice, halloc, hbcoe]
    set x := (w : ℝ) / μ with hxdef
    have hx : 0 ≤ x := div_nonneg w.2 hμ.le
    have hw : (w : ℝ) = μ * x := by
      rw [hxdef]
      field_simp
    have htan := le_add_derivWithin_mul_sub (hU i) (hd.1.1 i) hx
    have hlin : derivWithin (G.utility i) (Ici 0) (d i) * (x - d i) ≤ μ * (x - d i) := by
      rcases (hd.1.1 i).eq_or_lt with h0 | hpos
      · have h1 := hle i
        rw [← h0] at h1 ⊢
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_right h1 hx
      · rw [heq i hpos]
    rw [hw]
    have e : μ * (x - d i) = μ * x - μ * d i := by ring
    linarith
  · -- uniqueness: both allocations are the unique social optimum, and the prices agree
    have hd := G.isSocialOptimum_of_isPriceTakingEquilibrium b hb
    have hd' := G.isSocialOptimum_of_isPriceTakingEquilibrium b' hb'
    have hdd : G.allocation b = G.allocation b' := G.eq_of_isSocialOptimum hU hstrict hd hd'
    have htot : 0 < totalBid b := by
      have h := hb.1
      rw [price] at h
      exact (div_pos_iff_of_pos_right G.capacity_pos).mp h
    obtain ⟨k, hk⟩ : ∃ k, 0 < G.allocation b k := by
      by_contra h
      simp only [not_exists, not_lt] at h
      have h1 : ∑ i, G.allocation b i ≤ 0 := Finset.sum_nonpos fun i _ => h i
      rw [G.sum_allocation_of_totalBid_pos b htot] at h1
      linarith [G.capacity_pos]
    have hk' : 0 < G.allocation b' k := hdd ▸ hk
    have hp : G.price b = G.price b' := by
      rw [G.price_eq_derivWithin hU hb hk, G.price_eq_derivWithin hU hb' hk', hdd]
    funext i
    apply NNReal.coe_injective
    have h1 := G.allocation_eq_bid_div_price b i
    have h2 := G.allocation_eq_bid_div_price b' i
    have hp0 : G.price b ≠ 0 := hb.1.ne'
    have hp0' : G.price b' ≠ 0 := hb'.1.ne'
    have e1 : (b i : ℝ) = G.allocation b i * G.price b := by
      rw [h1]
      field_simp
    have e2 : (b' i : ℝ) = G.allocation b' i * G.price b' := by
      rw [h2]
      field_simp
    rw [e1, e2, hdd, hp]

end Model

end MathlibExt.GameTheory.MechanismDesign.Kelly
