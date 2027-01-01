/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Splitting a data budget over domains whose losses follow power laws

A model is trained on $N > 0$ tokens drawn from a finite nonempty set of domains, a share $w_i > 0$
from domain $i$, with $\sum_i w_i = 1$. Domain $i$ contributes the loss $c_i (w_i N)^{-\alpha_i}$
with $c_i > 0$ and $\alpha_i > 0$, so the total loss is

$$L_N(w) = \sum_i c_i (w_i N)^{-\alpha_i}.$$

For any positive exponents and every budget $N > 0$ there is exactly one best split. As the budget
grows, the share of the domain with the unique smallest exponent, the one whose loss falls slowest,
tends to $1$. With a common exponent $\alpha$, the best split is $w_i \propto c_i^{1/(1+\alpha)}$
and the least loss is $N^{-\alpha} (\sum_i c_i^{1/(1+\alpha)})^{1+\alpha}$; for $\alpha = 1$ and
$c_i = (\omega_i \sigma_i)^2$ this is Neyman's allocation in stratified sampling, for strata of
weights $\omega_i > 0$ and standard deviations $\sigma_i > 0$.

* `mixLoss`: the total loss $L_N(w)$.
* `existsUnique_isMinOn`: for a finite nonempty set of domains, positive constants and any positive
  exponents, every budget $N > 0$ has exactly one best split.
* `tendsto_share`: for positive constants and exponents with a unique smallest exponent, the share
  of that domain in the best splits tends to $1$ as the budget grows.
* `common_exponent`: for a finite nonempty set of domains, positive constants, a common exponent
  $\alpha > 0$ and a budget $N > 0$, the best split is
  $w_i = c_i^{1/(1+\alpha)} / \sum_k c_k^{1/(1+\alpha)}$, with the least loss
  $N^{-\alpha} (\sum_i c_i^{1/(1+\alpha)})^{1+\alpha}$.

**Reading.** For two domains with the constants $1$ and $8$ and the common exponent $1/2$, the best
split is $(1/5, 4/5)$, with the least loss $5^{3/2}$ for $N = 1$ (tests).

## References

* J. Ye et al., *Data Mixing Laws: Optimizing Data Mixtures by Predicting Language Modeling
  Performance*, ICLR, 2025.
-/

@[expose] public section

namespace Cslib.MachineLearning.LanguageModels.DataMixture

open Finset Filter Topology

variable {ι : Type*} [Fintype ι]

/-- **The total loss $L_N(w) = \sum_i c_i (w_i N)^{-\alpha_i}$.** For constants $c_i$, exponents
$\alpha_i$, a budget $N$ and shares $w_i$ of finitely many domains, the sum of
$c_i (w_i N)^{-\alpha_i}$. The splits are taken in the open simplex, with $w_i > 0$ and
$\sum_i w_i = 1$: with Lean's convention $0^{-\alpha} = 0$ for $\alpha > 0$, a share $0$ would
contribute no loss, whereas the loss of a domain without data is meant to be infinite.

Source: introduced here, as notation. Laws of another form for the loss as a function of the mixture
are fitted in J. Ye et al., *Data Mixing Laws: Optimizing Data Mixtures by Predicting Language
Modeling Performance*, ICLR, 2025. -/
noncomputable def mixLoss (c α : ι → ℝ) (N : ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, c i * (w i * N) ^ (-α i)


-- the tangent line of `x ↦ x ^ (-a)` at `y` lies strictly below the curve away from `y`
private theorem tangent_lt {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    y ^ (-a) - a * y ^ (-a - 1) * (x - y) < x ^ (-a) := by
  set t := x / y with ht
  have htpos : 0 < t := div_pos hx hy
  have hxt : x = y * t := by rw [ht]; field_simp
  set u := Real.log t with hu
  have hu0 : u ≠ 0 := by
    intro h
    have : t = 1 := by
      have := Real.exp_log htpos
      rw [← hu, h, Real.exp_zero] at this
      exact this.symm
    apply hxy
    rw [hxt, this, mul_one]
  have key : 1 + a < Real.exp (-a * u) + a * Real.exp u := by
    have hne : -a * u ≠ u := by
      intro h
      have : (1 + a) * u = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · exact hu0 h1
    have h := strictConvexOn_exp.2 (Set.mem_univ (-a * u)) (Set.mem_univ u) hne
      (by positivity : (0 : ℝ) < 1 / (1 + a)) (by positivity : (0 : ℝ) < a / (1 + a))
      (by rw [← add_div, div_self (by linarith)])
    simp only [smul_eq_mul] at h
    have e : 1 / (1 + a) * (-a * u) + a / (1 + a) * u = 0 := by
      field_simp; ring
    rw [e, Real.exp_zero] at h
    have h1a : 0 < 1 + a := by linarith
    have hm := mul_lt_mul_of_pos_left h h1a
    have e2 : (1 + a) * (1 / (1 + a) * Real.exp (-a * u) + a / (1 + a) * Real.exp u) =
        Real.exp (-a * u) + a * Real.exp u := by field_simp
    rw [e2, mul_one] at hm
    exact hm
  have htu : Real.exp u = t := Real.exp_log htpos
  have hrt : t ^ (-a) = Real.exp (-a * u) := by
    rw [Real.rpow_def_of_pos htpos, ← hu, mul_comm]
  have hya : 0 < y ^ (-a) := Real.rpow_pos_of_pos hy _
  have hy1 : y ^ (-a - 1) = y ^ (-a) / y := Real.rpow_sub_one hy.ne' _
  rw [hxt, Real.mul_rpow hy.le htpos.le, hy1, hrt]
  have : y ^ (-a) / y * (y * t - y) = y ^ (-a) * (t - 1) := by field_simp
  rw [mul_assoc, this]
  rw [← htu]
  nlinarith [mul_lt_mul_of_pos_left key hya]

-- the tangent inequality, with equality allowed
private theorem tangent_le {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    y ^ (-a) - a * y ^ (-a - 1) * (x - y) ≤ x ^ (-a) := by
  rcases eq_or_ne x y with h | h
  · subst h; simp
  · exact (tangent_lt ha hx hy h).le

-- a split at which every marginal gain `α K w ^ (-α - 1)` is the same level is the unique minimizer
private theorem sum_lt_of_level {K α w x : ι → ℝ} (hK : ∀ i, 0 < K i) (hα : ∀ i, 0 < α i)
    (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) (hsum : ∑ i, x i = ∑ i, w i) {c : ℝ}
    (hc : ∀ i, α i * K i * w i ^ (-α i - 1) = c) (hne : x ≠ w) :
    ∑ i, K i * w i ^ (-α i) < ∑ i, K i * x i ^ (-α i) := by
  have hle : ∀ i, K i * w i ^ (-α i) - c * (x i - w i) ≤ K i * x i ^ (-α i) := fun i => by
    have := mul_le_mul_of_nonneg_left (tangent_le (hα i) (hx i) (hw i)) (hK i).le
    rw [← hc i]; nlinarith
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ w i := by
    by_contra h; push Not at h; exact hne (funext h)
  have hlt : K i₀ * w i₀ ^ (-α i₀) - c * (x i₀ - w i₀) < K i₀ * x i₀ ^ (-α i₀) := by
    have := mul_lt_mul_of_pos_left (tangent_lt (hα i₀) (hx i₀) (hw i₀) hi₀) (hK i₀)
    rw [← hc i₀]; nlinarith
  have h := Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ _, hlt⟩
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, sub_self,
    mul_zero, sub_zero] at h
  exact h

-- the loss in the form `∑ K w ^ (-α)` with `K = c N ^ (-α)`
private theorem mixLoss_eq (c α : ι → ℝ) {N : ℝ} (hN : 0 < N) {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    mixLoss c α N w = ∑ i, c i * N ^ (-α i) * w i ^ (-α i) := by
  unfold mixLoss
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.mul_rpow (hw i).le hN.le]; ring

-- the share of a domain at the level `λ`
private noncomputable def share (K α : ι → ℝ) (l : ℝ) (i : ι) : ℝ :=
  (α i * K i / l) ^ (1 / (1 + α i))

omit [Fintype ι] in
-- at the share of the level `λ`, the marginal gain of every domain is `λ`
private theorem gain_share {K α : ι → ℝ} (hK : ∀ i, 0 < K i) (hα : ∀ i, 0 < α i) {l : ℝ}
    (hl : 0 < l) (i : ι) : α i * K i * share K α l i ^ (-α i - 1) = l := by
  have hz : 0 < α i * K i / l := div_pos (mul_pos (hα i) (hK i)) hl
  unfold share
  rw [← Real.rpow_mul hz.le]
  have : 1 / (1 + α i) * (-α i - 1) = -1 := by
    have : 1 + α i ≠ 0 := by linarith [hα i]
    field_simp; ring
  rw [this, Real.rpow_neg_one, inv_div, mul_comm]
  exact div_mul_cancel₀ l (mul_pos (hα i) (hK i)).ne'

omit [Fintype ι] in
-- the shares are positive
private theorem share_pos {K α : ι → ℝ} (hK : ∀ i, 0 < K i) (hα : ∀ i, 0 < α i) {l : ℝ}
    (hl : 0 < l) (i : ι) : 0 < share K α l i :=
  Real.rpow_pos_of_pos (div_pos (mul_pos (hα i) (hK i)) hl) _

-- some level makes the shares sum to `1`
private theorem exists_level [Nonempty ι] {K α : ι → ℝ} (hK : ∀ i, 0 < K i) (hα : ∀ i, 0 < α i) :
    ∃ l, 0 < l ∧ ∑ i, share K α l i = 1 := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set l₁ := α i₀ * K i₀ with hl₁
  set l₂ := ∑ i, α i * K i * n ^ (1 + α i) with hl₂
  have hpos : ∀ i, 0 < α i * K i := fun i => mul_pos (hα i) (hK i)
  have hl₁pos : 0 < l₁ := hpos i₀
  have hterm : ∀ i, α i * K i ≤ α i * K i * n ^ (1 + α i) := fun i =>
    le_mul_of_one_le_right (hpos i).le (Real.one_le_rpow hn1 (by linarith [hα i]))
  have hle₂ : ∀ i, α i * K i * n ^ (1 + α i) ≤ l₂ := fun i =>
    Finset.single_le_sum (f := fun i => α i * K i * n ^ (1 + α i))
      (fun i _ => (mul_pos (hpos i) (Real.rpow_pos_of_pos (by linarith) _)).le) (Finset.mem_univ i)
  have hl12 : l₁ ≤ l₂ := (hterm i₀).trans (hle₂ i₀)
  have hcont : ContinuousOn (fun l => ∑ i, share K α l i) (Set.Icc l₁ l₂) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine ContinuousOn.rpow_const (continuousOn_const.div continuousOn_id fun l hl => ?_)
      fun _ _ => Or.inr (by positivity [hα i])
    exact (hl₁pos.trans_le hl.1).ne'
  have hf1 : 1 ≤ ∑ i, share K α l₁ i := by
    have h1 : share K α l₁ i₀ = 1 := by
      unfold share; rw [div_self hl₁pos.ne', Real.one_rpow]
    rw [← h1]
    exact Finset.single_le_sum (fun i _ => (share_pos hK hα hl₁pos i).le) (Finset.mem_univ i₀)
  have hf2 : ∑ i, share K α l₂ i ≤ 1 := by
    have hl₂pos : 0 < l₂ := hl₁pos.trans_le hl12
    have hb : ∀ i, share K α l₂ i ≤ 1 / n := fun i => by
      unfold share
      have hbase : α i * K i / l₂ ≤ (1 / n) ^ (1 + α i) := by
        rw [div_le_iff₀ hl₂pos, Real.div_rpow zero_le_one (by linarith), Real.one_rpow]
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
        exact hle₂ i
      calc (α i * K i / l₂) ^ (1 / (1 + α i)) ≤ ((1 / n) ^ (1 + α i)) ^ (1 / (1 + α i)) :=
            Real.rpow_le_rpow (div_pos (hpos i) hl₂pos).le hbase (by positivity [hα i])
        _ = 1 / n := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith [hα i]),
              Real.rpow_one]
    calc ∑ i, share K α l₂ i ≤ ∑ _i : ι, 1 / n := Finset.sum_le_sum fun i _ => hb i
      _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]; field_simp
  obtain ⟨l, hl, hl1⟩ := intermediate_value_Icc' hl12 hcont ⟨hf2, hf1⟩
  exact ⟨l, hl₁pos.trans_le hl.1, hl1⟩

-- for every budget the best split is the share at some level
private theorem isMinOn_share [Nonempty ι] {c α : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hα : ∀ i, 0 < α i) {N : ℝ} (hN : 0 < N) :
    ∃ l, 0 < l ∧ ∑ i, share (fun i => c i * N ^ (-α i)) α l i = 1 ∧
      ∀ x : ι → ℝ, (∀ i, 0 < x i) → ∑ i, x i = 1 → x ≠ share (fun i => c i * N ^ (-α i)) α l →
        mixLoss c α N (share (fun i => c i * N ^ (-α i)) α l) < mixLoss c α N x := by
  have hK : ∀ i, 0 < c i * N ^ (-α i) := fun i => mul_pos (hc i) (Real.rpow_pos_of_pos hN _)
  obtain ⟨l, hl, hsum⟩ := exists_level hK hα
  refine ⟨l, hl, hsum, fun x hx hx1 hne => ?_⟩
  rw [mixLoss_eq c α hN (share_pos hK hα hl), mixLoss_eq c α hN hx]
  exact sum_lt_of_level hK hα (share_pos hK hα hl) hx (by rw [hx1, hsum]) (gain_share hK hα hl) hne

/-- **For a finite nonempty set of domains, positive constants and any positive exponents, every
budget $N > 0$ has exactly one best split into positive shares of sum $1$.** For finitely many
domains, at least one, with $c_i > 0$ and $\alpha_i > 0$, and $N > 0$, exactly one split $w$ with
$w_i > 0$ and $\sum_i w_i = 1$ minimizes $L_N$ over these splits.

Source: derived here. -/
theorem existsUnique_isMinOn [Nonempty ι] {c α : ι → ℝ} (hc : ∀ i, 0 < c i) (hα : ∀ i, 0 < α i)
    {N : ℝ} (hN : 0 < N) :
    ∃! w : ι → ℝ, w ∈ {w : ι → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1} ∧
      IsMinOn (mixLoss c α N) {w : ι → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1} w := by
  have hK : ∀ i, 0 < c i * N ^ (-α i) := fun i => mul_pos (hc i) (Real.rpow_pos_of_pos hN _)
  obtain ⟨l, hl, hsum, hmin⟩ := isMinOn_share hc hα hN
  refine ⟨share (fun i => c i * N ^ (-α i)) α l, ⟨⟨share_pos hK hα hl, hsum⟩, fun x hx => ?_⟩,
    fun y ⟨hy, hymin⟩ => ?_⟩
  · by_cases h : x = share (fun i => c i * N ^ (-α i)) α l
    · subst h; exact le_refl _
    · exact (hmin x hx.1 hx.2 h).le
  · by_contra h
    have h1 := hmin y hy.1 hy.2 h
    have h2 := hymin (show share (fun i => c i * N ^ (-α i)) α l ∈ _ from
      ⟨share_pos hK hα hl, hsum⟩)
    exact absurd h2 (not_le.2 h1)

/-- **For finitely many domains, positive constants and positive exponents with a unique smallest
one, the share of the domain with the smallest exponent in the best splits tends to $1$ as the
budget grows.** For finitely many domains with $c_i > 0$ and
$\alpha_i > 0$, a domain $j$ with $\alpha_j < \alpha_i$ for every $i \ne j$, and best splits $w(N)$
of every budget $N > 0$, the share $w_j(N)$ tends to $1$ as $N \to \infty$.

Source: derived here. -/
theorem tendsto_share {c α : ι → ℝ} (hc : ∀ i, 0 < c i) (hα : ∀ i, 0 < α i) {j : ι}
    (hj : ∀ i, i ≠ j → α j < α i) (w : ℝ → ι → ℝ)
    (hw : ∀ N, 0 < N → w N ∈ {w : ι → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1} ∧
      IsMinOn (mixLoss c α N) {w : ι → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1} (w N)) :
    Tendsto (fun N => w N j) atTop (𝓝 1) := by
  have : Nonempty ι := ⟨j⟩
  have hK : ∀ N, 0 < N → ∀ i, 0 < c i * N ^ (-α i) := fun N hN i =>
    mul_pos (hc i) (Real.rpow_pos_of_pos hN _)
  -- the best splits are the shares at some level
  have hrep : ∀ N, 0 < N → ∃ l, 0 < l ∧ w N = share (fun i => c i * N ^ (-α i)) α l := by
    intro N hN
    obtain ⟨l, hl, hsum, hmin⟩ := isMinOn_share hc hα hN
    refine ⟨l, hl, ?_⟩
    by_contra h
    have h1 := hmin (w N) (hw N hN).1.1 (hw N hN).1.2 h
    have h2 := (hw N hN).2 (show share (fun i => c i * N ^ (-α i)) α l ∈ _ from
      ⟨share_pos (hK N hN) hα hl, hsum⟩)
    exact absurd h2 (not_le.2 h1)
  -- every other share is at most a constant times a negative power of the budget
  have hother : ∀ i, i ≠ j → Tendsto (fun N => w N i) atTop (𝓝 0) := by
    intro i hij
    have hp : 0 < 1 / (1 + α i) := by have := hα i; positivity
    have he : 0 < (α i - α j) * (1 / (1 + α i)) := mul_pos (by linarith [hj i hij]) hp
    have hA : 0 ≤ α i * c i / (α j * c j) := by
      have := hα i; have := hα j; have := hc i; have := hc j; positivity
    have hbound : ∀ N, 0 < N → w N i ≤ (α i * c i / (α j * c j)) ^ (1 / (1 + α i)) *
        N ^ (-((α i - α j) * (1 / (1 + α i)))) := by
      intro N hN
      obtain ⟨l, hl, hwN⟩ := hrep N hN
      have hj1 : w N j ≤ 1 := by
        rw [← (hw N hN).1.2]
        exact Finset.single_le_sum (fun k _ => ((hw N hN).1.1 k).le) (Finset.mem_univ j)
      have hzj : α j * (c j * N ^ (-α j)) ≤ l := by
        by_contra hlt
        push Not at hlt
        have hz : 1 < α j * (c j * N ^ (-α j)) / l := (one_lt_div hl).2 hlt
        have := Real.one_lt_rpow hz (by have := hα j; positivity : (0 : ℝ) < 1 / (1 + α j))
        rw [hwN] at hj1
        exact absurd hj1 (not_le.2 this)
      have hKj : 0 < α j * (c j * N ^ (-α j)) := mul_pos (hα j) (hK N hN j)
      rw [hwN]
      unfold share
      calc (α i * (c i * N ^ (-α i)) / l) ^ (1 / (1 + α i))
          ≤ (α i * (c i * N ^ (-α i)) / (α j * (c j * N ^ (-α j)))) ^ (1 / (1 + α i)) :=
            Real.rpow_le_rpow (div_pos (mul_pos (hα i) (hK N hN i)) hl).le
              (div_le_div_of_nonneg_left (mul_pos (hα i) (hK N hN i)).le hKj hzj) hp.le
        _ = (α i * c i / (α j * c j) * N ^ (α j - α i)) ^ (1 / (1 + α i)) := by
            congr 1
            rw [show α j - α i = -α i - -α j by ring, Real.rpow_sub hN]
            have := Real.rpow_pos_of_pos hN (-α j)
            have := hα j; have := hc j
            field_simp
        _ = (α i * c i / (α j * c j)) ^ (1 / (1 + α i)) *
              N ^ (-((α i - α j) * (1 / (1 + α i)))) := by
            rw [Real.mul_rpow hA (Real.rpow_pos_of_pos hN _).le, ← Real.rpow_mul hN.le]
            congr 2; ring
    have hlim := (tendsto_rpow_neg_atTop he).const_mul ((α i * c i / (α j * c j)) ^ (1 / (1 + α i)))
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN using ((hw N hN).1.1 i).le
    · filter_upwards [eventually_gt_atTop 0] with N hN using hbound N hN
  -- the share of the slowest domain is one minus the others
  let _ : DecidableEq ι := (Fintype.equivFin ι).decidableEq
  have hsum : Tendsto (fun N => 1 - ∑ i ∈ Finset.univ.erase j, w N i) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    rw [show (0 : ℝ) = ∑ _i ∈ Finset.univ.erase j, (0 : ℝ) by simp]
    exact tendsto_finsetSum _ fun i hi => hother i (Finset.ne_of_mem_erase hi)
  rw [sub_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have := Finset.add_sum_erase Finset.univ (w N) (Finset.mem_univ j)
  rw [(hw N hN).1.2] at this
  linarith

/-- **For a finite nonempty set of domains, positive constants, a common exponent $\alpha > 0$ and a
budget $N > 0$, the best split is
$w_i = c_i^{1/(1+\alpha)} / \sum_k c_k^{1/(1+\alpha)}$, with the least loss
$N^{-\alpha} (\sum_i c_i^{1/(1+\alpha)})^{1+\alpha}$.** For finitely many domains, at least one,
with $c_i > 0$, the exponent $\alpha > 0$ for every domain and $N > 0$, let
$S = \sum_i c_i^{1/(1+\alpha)}$. The split $c_i^{1/(1+\alpha)}/S$ has positive shares of sum $1$,
minimizes $L_N$ over these splits, and $L_N$ takes there the value $N^{-\alpha} S^{1+\alpha}$. For
$\alpha = 1$ and $c_i = (\omega_i \sigma_i)^2$ this is Neyman's allocation of stratified sampling,
for strata of weights $\omega_i > 0$ and standard deviations $\sigma_i > 0$.

Source: derived here; for $\alpha = 1$, J. Neyman, *On the two different aspects of the
representative method*, Journal of the Royal Statistical Society 97, 1934, in substance. -/
theorem common_exponent [Nonempty ι] {c : ι → ℝ} (hc : ∀ i, 0 < c i) {α : ℝ} (hα : 0 < α) {N : ℝ}
    (hN : 0 < N) :
    let S := ∑ i, c i ^ (1 / (1 + α))
    (fun i => c i ^ (1 / (1 + α)) / S) ∈ {w : ι → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1} ∧
    IsMinOn (mixLoss c (fun _ => α) N) {w : ι → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1}
      (fun i => c i ^ (1 / (1 + α)) / S) ∧
    mixLoss c (fun _ => α) N (fun i => c i ^ (1 / (1 + α)) / S) = N ^ (-α) * S ^ (1 + α) := by
  intro S
  have h1α : 0 < 1 + α := by linarith
  have hcp : ∀ i, 0 < c i ^ (1 / (1 + α)) := fun i => Real.rpow_pos_of_pos (hc i) _
  have hS : 0 < S := Finset.sum_pos (fun i _ => hcp i) Finset.univ_nonempty
  have hwpos : ∀ i, 0 < c i ^ (1 / (1 + α)) / S := fun i => div_pos (hcp i) hS
  have hmem : (fun i => c i ^ (1 / (1 + α)) / S) ∈ {w : ι → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1} :=
    ⟨hwpos, by rw [← Finset.sum_div]; exact div_self hS.ne'⟩
  have hK : ∀ i, 0 < c i * N ^ (-α) := fun i => mul_pos (hc i) (Real.rpow_pos_of_pos hN _)
  -- the power of a share
  have hpow : ∀ (i : ι) (r : ℝ), (c i ^ (1 / (1 + α)) / S) ^ r =
      c i ^ (1 / (1 + α) * r) / S ^ r := fun i r => by
    rw [Real.div_rpow (hcp i).le hS.le, ← Real.rpow_mul (hc i).le]
  have hgain : ∀ i, α * (c i * N ^ (-α)) * (c i ^ (1 / (1 + α)) / S) ^ (-α - 1) =
      α * N ^ (-α) * S ^ (1 + α) := fun i => by
    rw [hpow, show 1 / (1 + α) * (-α - 1) = -1 by field_simp; ring, Real.rpow_neg_one,
      show -α - 1 = -(1 + α) by ring, Real.rpow_neg hS.le]
    have := hc i
    field_simp
  refine ⟨hmem, fun x hx => ?_, ?_⟩
  · by_cases h : x = fun i => c i ^ (1 / (1 + α)) / S
    · subst h; exact le_refl _
    · change mixLoss c (fun _ => α) N _ ≤ mixLoss c (fun _ => α) N x
      rw [mixLoss_eq c _ hN hwpos, mixLoss_eq c _ hN hx.1]
      exact (sum_lt_of_level (α := fun _ => α) hK (fun _ => hα) hwpos hx.1
        (by rw [hx.2, hmem.2]) hgain h).le
  · rw [mixLoss_eq c _ hN hwpos]
    have hterm : ∀ i, c i * N ^ (-α) * (c i ^ (1 / (1 + α)) / S) ^ (-α) =
        N ^ (-α) * S ^ α * c i ^ (1 / (1 + α)) := fun i => by
      rw [hpow, Real.rpow_neg hS.le, div_inv_eq_mul]
      have e : c i * c i ^ (1 / (1 + α) * -α) = c i ^ (1 / (1 + α)) := by
        rw [show c i * c i ^ (1 / (1 + α) * -α) = c i ^ (1 + 1 / (1 + α) * -α) by
          rw [Real.rpow_add (hc i), Real.rpow_one]]
        congr 1; field_simp; ring
      rw [← e]; ring
    simp only [hterm, ← Finset.mul_sum]
    rw [Real.rpow_add hS, Real.rpow_one]
    ring

end Cslib.MachineLearning.LanguageModels.DataMixture
