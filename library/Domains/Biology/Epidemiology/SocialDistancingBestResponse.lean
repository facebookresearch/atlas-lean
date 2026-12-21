/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Bang-bang threshold best responses in social distancing games

In the social distancing game of I. Kordonis, A.-R. Lagos and G. P. Papavassilopoulos, a
continuum of players choose their socialization `u_i(t) ∈ [u_m, u_M]` while an SIR epidemic runs;
player `i` is susceptible with probability `S_i`, with `Ṡ_i = -r u_i S_i I_f`, and has the cost
`J_i = G_i (1 - S_i(T)) - s_i ∫₀ᵀ u_i ū dt`, where `I_f` is the density of infected people in
public places and `ū = κ + ũ` adds the mean action `ũ` to a constant `κ`. Decisions are constant
on `N` intervals `[t_k, t_{k+1})`, with action `u_k` on the `k`-th one.

This file studies one player's best response given the aggregates. The aggregates enter only as
data: the integrals `I k = ∫_{t_k}^{t_{k+1}} I_f` (required positive) and
`ubar k = ∫_{t_k}^{t_{k+1}} ū` over the decision intervals, and, for the reduction of `J_i`, the
time functions `I_f` and `ū` themselves. The continuum of players, the population's SIR dynamics
and the integrals over players that define `I_f` and `ũ` are not modelled, and neither are the
equations for `I_i`, `R_i` and `D_i`, which do not enter `J_i`.

## Main definitions

* `auxCost`: the auxiliary cost `J̃(u) = -b exp(-r ∑ u_k I^f_k) - ∑ u_k ū_k`, with
  `b = S_i(0) G_i / s_i`.
* `exposureValue`: the value `f A`, in `EReal`, of the linear program "minimize `-∑ u_k ū_k`
  over `u ∈ [u_m, u_M]^N` with `∑ u_k I^f_k = A / r`", with `f A = ⊤` when no action
  satisfies that constraint.
* `thresholdAction`: the action that plays `u_M` in the periods with `ū_k / I^f_k > λ'` and `u_m`
  in the others.

## Main result

`bestResponse_bangBang_threshold`, for `r > 0`, `u_m ≤ u_M` and every `I^f_k > 0`:

* for decision times `t_0 < ⋯ < t_N`, `s > 0`, aggregate time functions whose integrals over the
  intervals are `I^f_k` and `ū_k` (`I_f` continuous on each open interval, both integrable on
  each interval), and functions `S u` that are continuous on `[t_0, t_N]`, start at `S₀` and
  solve `Ṡ = -r u(τ) S I_f(τ)` on each open interval for the piecewise-constant action
  `u(τ)` (`piecewiseAction`) of each `u ∈ [u_m, u_M]^N`: `S u t_N = S₀ exp(-r ∫ u I_f)
  = S₀ exp(-r ∑ u_k I^f_k)`, `J_i(u) = G_i + s_i J̃(u)` with `b = S₀ G_i / s_i`, and so `J_i` and
  `J̃` have the same minimizers over `[u_m, u_M]^N`;
* if `b ≥ 0`, and `b > 0` or every `ū_k ≠ 0`: every minimizer of `J̃` over `[u_m, u_M]^N` is
  bang-bang, there are at most `N + 1` of them, each is a threshold rule in the ratios
  `ū_k / I^f_k`, and any two are comparable coordinatewise;
* for every `b`: minimizing `J̃` is equivalent to minimizing `A ↦ -b e^{-A} + f A`, with the
  same optimal value;
* `f = ⊤` outside `[A_m, A_M] = [r u_m ∑ I^f_k, r u_M ∑ I^f_k]`, and on `[A_m, A_M]` it is a real
  function that is continuous, convex, affine on each piece of a subdivision into at most `N`
  pieces, and non-increasing when every `ū_k ≥ 0`;
* for `b ≥ 0`, a threshold action with `λ' ∈ {ū_k / I^f_k} ∪ {0}` that is best among these
  candidates lies in `[u_m, u_M]^N` and is a minimizer (Corollary 1);
* for minimizers `u₁` of `J̃` with `b₁` and `u₂` of `J̃` with `b₂`, where `0 ≤ b₁ < b₂`: the
  exposure `r ∑ u₂_k I^f_k` is at most `r ∑ u₁_k I^f_k`, and `u₂ ≤ u₁` coordinatewise
  (Proposition 2).

The hypothesis "`b > 0` or every `ū_k ≠ 0`" cannot be dropped: for `b = 0`, `u_m < u_M` and
`ū_k = 0`, the auxiliary cost does not depend on `u_k`, so changing the `k`-th entry of a
minimizer within `[u_m, u_M]` gives another minimizer, which need not be bang-bang; with two such
periods there are minimizers that are not comparable. The source's
model has `κ > 0` and `u_m > 0`, so every `ū_k > 0` and the hypothesis holds; there `f` is also
non-increasing.

## References

* I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, *Dynamic Games of Social Distancing During
  an Epidemic: Analysis of Asymmetric Solutions*, Dynamic Games and Applications 12 (2022),
  214–236, doi:10.1007/s13235-021-00403-1: Section 2, Equations (1)–(8) and Assumptions 1–5;
  Section 3, Equations (9)–(10), Propositions 1–2 and Corollary 1; Appendix A.2–A.3 (proofs).
-/

@[expose] public section

open Set Finset MeasureTheory

namespace Domains.Biology.Epidemiology.SocialDistancingBestResponse

variable {N : ℕ}

-- The action vectors whose entries all lie in `[uMin, uMax]`.
def actionSet (uMin uMax : ℝ) : Set (Fin N → ℝ) :=
  Set.univ.pi fun _ => Icc uMin uMax

/-- **Auxiliary cost of a player in the social distancing game.** For the infection rate `r`, the
player's type parameter `b` (in the model `b = S_i(0) G_i / s_i`), the aggregates `I k = I^f_k`
and `ubar k = ū_k` of the `N` decision intervals, and an action vector `u`, the auxiliary cost is
`J̃(u) = -b * exp (-(r * ∑ k, u k * I k)) - ∑ k, u k * ubar k`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, Dynamic Games and Applications 12
(2022), 214–236, Equation (7). -/
noncomputable def auxCost (r b : ℝ) (I ubar u : Fin N → ℝ) : ℝ :=
  -b * Real.exp (-(r * ∑ k, u k * I k)) - ∑ k, u k * ubar k

/-- **Exposure value function of the social distancing best-response problem.** For an exposure
level `A`, `exposureValue r uMin uMax I ubar A` is the infimum in `EReal` of `-∑ k, u k * ubar k`
over the action vectors `u` with every `u k ∈ [uMin, uMax]` and `∑ k, u k * I k = A / r`. The
infimum of the empty set is `⊤`, so the value is `⊤` when no such action exists; `A / r` is
Lean's division, with `A / 0 = 0`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, Dynamic Games and Applications 12
(2022), 214–236, Equation (10). -/
noncomputable def exposureValue (r uMin uMax : ℝ) (I ubar : Fin N → ℝ) (A : ℝ) : EReal :=
  ⨅ (u : Fin N → ℝ) (_ : u ∈ actionSet uMin uMax ∧ ∑ k, u k * I k = A / r),
    ((-∑ k, u k * ubar k : ℝ) : EReal)

/-- **Threshold action of the social distancing best-response problem.** For a threshold `lam`,
the action plays `uMax` in the periods `k` with `lam < ubar k / I k` and `uMin` in the others,
those with `ubar k / I k ≤ lam`; `ubar k / I k` is Lean's division, with `x / 0 = 0`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, Dynamic Games and Applications 12
(2022), 214–236, Corollary 1 (the actions `u^{λ'}`). -/
noncomputable def thresholdAction (uMin uMax lam : ℝ) (I ubar : Fin N → ℝ) : Fin N → ℝ :=
  fun k => if lam < ubar k / I k then uMax else uMin

-- The sum over `k` of `u k` times the indicator of `[t k, t (k + 1))`. For strictly increasing
-- times these intervals are disjoint, so it is the piecewise-constant action `τ ↦ u k` on
-- `[t k, t (k + 1))`, and `0` outside `[t 0, t N)`.
noncomputable def piecewiseAction (t : Fin (N + 1) → ℝ) (u : Fin N → ℝ) (τ : ℝ) : ℝ :=
  ∑ k, (Ico (t k.castSucc) (t k.succ)).indicator (fun _ => u k) τ

section Proofs

variable {r b uMin uMax : ℝ} {I ubar u : Fin N → ℝ}

private theorem mem_actionSet : u ∈ actionSet uMin uMax ↔ ∀ k, u k ∈ Icc uMin uMax := by
  simp only [actionSet, Set.mem_univ_pi]

private theorem sum_update_mul (u c : Fin N → ℝ) (k : Fin N) (x : ℝ) :
    ∑ j, Function.update u k x j * c j = ∑ j, u j * c j + (x - u k) * c k := by
  have h : ∀ j, Function.update u k x j * c j =
      u j * c j + if j = k then (x - u k) * c k else 0 := by
    intro j
    by_cases hj : j = k
    · subst hj; simp only [Function.update_self, ite_true]; ring
    · simp [hj]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem auxCost_update (k : Fin N) (x : ℝ) :
    auxCost r b I ubar (Function.update u k x) =
      -b * Real.exp (-(r * (∑ j, u j * I j + (x - u k) * I k))) -
        (∑ j, u j * ubar j + (x - u k) * ubar k) := by
  simp only [auxCost, sum_update_mul]

private theorem exposure_mem_Icc (hI : ∀ k, 0 < I k) (hu : u ∈ actionSet uMin uMax) :
    uMin * ∑ k, I k ≤ ∑ k, u k * I k ∧ ∑ k, u k * I k ≤ uMax * ∑ k, I k := by
  rw [mem_actionSet] at hu
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ => by nlinarith [(hu k).1, hI k],
    Finset.sum_le_sum fun k _ => by nlinarith [(hu k).2, hI k]⟩

/- For `r > 0`, every `I k > 0`, `b ≥ 0`, and `b > 0` or `ubar k ≠ 0`: a minimizer `u` of the
auxiliary cost over `[uMin, uMax]^N` has `u k ∉ (uMin, uMax)`, since along the `k`-th coordinate the
auxiliary cost is strictly concave (`b > 0`) or affine with nonzero slope (`b = 0`,
`ubar k ≠ 0`). -/
private theorem not_isMinOn_of_mem_Ioo (hr : 0 < r) (hI : ∀ k, 0 < I k) (hb : 0 ≤ b) {k : Fin N}
    (hpos : 0 < b ∨ ubar k ≠ 0) (hu : u ∈ actionSet uMin uMax) (hk : u k ∈ Ioo uMin uMax) :
    ¬ IsMinOn (auxCost r b I ubar) (actionSet uMin uMax) u := by
  intro hmin
  have hlt : uMin < uMax := hk.1.trans hk.2
  have huk := mem_actionSet.1 hu k
  have hlo := isMinOn_iff.1 hmin (Function.update u k uMin)
    ((Set.update_mem_pi_iff_of_mem hu).2 fun _ => left_mem_Icc.2 hlt.le)
  have hhi := isMinOn_iff.1 hmin (Function.update u k uMax)
    ((Set.update_mem_pi_iff_of_mem hu).2 fun _ => right_mem_Icc.2 hlt.le)
  rw [auxCost_update] at hlo hhi
  simp only [auxCost] at hlo hhi
  set E := ∑ j, u j * I j
  set L := ∑ j, u j * ubar j
  set θ := (uMax - u k) / (uMax - uMin) with hθ
  have hd : 0 < uMax - uMin := by linarith
  have hθ0 : 0 < θ := div_pos (by linarith [hk.2]) hd
  have hθ1 : 0 < 1 - θ := by
    rw [hθ, one_sub_div hd.ne']; exact div_pos (by linarith [hk.1]) hd
  have hcomb : θ * (uMin - u k) + (1 - θ) * (uMax - u k) = 0 := by
    rw [hθ]; field_simp; ring
  rcases hb.lt_or_eq with hb' | hb0
  · -- strict concavity of the exposure term
    set p₁ := -(r * (E + (uMin - u k) * I k))
    set p₂ := -(r * (E + (uMax - u k) * I k))
    have hne : p₁ ≠ p₂ := by
      intro h
      have : r * I k * (uMax - uMin) = 0 := by simp only [p₁, p₂] at h; linarith
      have := mul_pos (mul_pos hr (hI k)) hd
      linarith
    have hp : θ • p₁ + (1 - θ) • p₂ = -(r * E) := by
      simp only [smul_eq_mul, p₁, p₂]; linear_combination (-(r * I k)) * hcomb
    have hexp := strictConvexOn_exp.2 (mem_univ p₁) (mem_univ p₂) hne hθ0 hθ1 (by ring)
    rw [hp] at hexp
    simp only [smul_eq_mul] at hexp
    have h1 := mul_le_mul_of_nonneg_left hlo hθ0.le
    have h2 := mul_le_mul_of_nonneg_left hhi hθ1.le
    have h3 := mul_lt_mul_of_pos_left hexp hb'
    have h4 : (θ * (uMin - u k) + (1 - θ) * (uMax - u k)) * ubar k = 0 := by rw [hcomb]; ring
    linarith
  · -- an affine cost with nonzero slope along the coordinate
    subst hb0
    have hk' : ubar k ≠ 0 := hpos.resolve_left (lt_irrefl 0)
    simp only [neg_zero, zero_mul, zero_sub] at hlo hhi
    have h1 : 0 ≤ ubar k := by nlinarith [hk.1]
    have h2 : ubar k ≤ 0 := by nlinarith [hk.2]
    exact hk' (le_antisymm h2 h1)

private theorem bangBang_of_isMinOn (hr : 0 < r) (hI : ∀ k, 0 < I k) (hb : 0 ≤ b)
    (hpos : 0 < b ∨ ∀ k, ubar k ≠ 0) (hu : u ∈ actionSet uMin uMax)
    (hmin : IsMinOn (auxCost r b I ubar) (actionSet uMin uMax) u) (k : Fin N) :
    u k = uMin ∨ u k = uMax := by
  have huk := mem_actionSet.1 hu k
  by_contra h
  push Not at h
  exact not_isMinOn_of_mem_Ioo hr hI hb (hpos.imp_right fun h => h k) hu
    ⟨lt_of_le_of_ne huk.1 (Ne.symm h.1), lt_of_le_of_ne huk.2 h.2⟩ hmin

private theorem auxCost_exchange (hI : ∀ k, 0 < I k) {j k : Fin N} (hjk : j ≠ k) (ε : ℝ) :
    auxCost r b I ubar
        (Function.update (Function.update u j (u j + ε / I j)) k (u k - ε / I k)) =
      auxCost r b I ubar u - ε * (ubar j / I j - ubar k / I k) := by
  have hk : Function.update u j (u j + ε / I j) k = u k := Function.update_of_ne hjk.symm _ _
  simp only [auxCost, sum_update_mul, hk]
  have hIj := (hI j).ne'
  have hIk := (hI k).ne'
  have h1 : ∑ i, u i * I i + (u j + ε / I j - u j) * I j + (u k - ε / I k - u k) * I k =
      ∑ i, u i * I i := by field_simp; ring
  rw [h1]
  ring

/- For `r > 0`, every `I k > 0`, `b ≥ 0`, `b > 0` or every `ubar k ≠ 0`, and `uMin < uMax`: in a
minimizer of the auxiliary cost over `[uMin, uMax]^N`, a period `j` played at `uMin` has a smaller
ratio `ubar j / I j` than a period `k` played at `uMax`. Otherwise moving exposure from `k` to `j`
lowers the cost (different ratios) or gives a minimizer that is not bang-bang (equal ratios). -/
private theorem ratio_lt_of_isMinOn (hr : 0 < r) (hI : ∀ k, 0 < I k) (hb : 0 ≤ b)
    (hpos : 0 < b ∨ ∀ k, ubar k ≠ 0) (hu : u ∈ actionSet uMin uMax)
    (hmin : IsMinOn (auxCost r b I ubar) (actionSet uMin uMax) u) (hlt : uMin < uMax)
    {j k : Fin N} (hj : u j = uMin) (hk : u k = uMax) : ubar j / I j < ubar k / I k := by
  have hjk : j ≠ k := by rintro rfl; rw [hj] at hk; exact hlt.ne hk
  by_contra hle
  push Not at hle
  have hmpos : 0 < min (I j) (I k) := lt_min (hI j) (hI k)
  have hd : 0 < uMax - uMin := sub_pos.2 hlt
  set ε := (uMax - uMin) * min (I j) (I k) / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hεj : ε / I j ≤ (uMax - uMin) / 2 := by
    rw [div_le_iff₀ (hI j), hε]
    nlinarith [min_le_left (I j) (I k)]
  have hεk : ε / I k ≤ (uMax - uMin) / 2 := by
    rw [div_le_iff₀ (hI k), hε]
    nlinarith [min_le_right (I j) (I k)]
  have hεj0 : 0 < ε / I j := div_pos hε0 (hI j)
  have hεk0 : 0 < ε / I k := div_pos hε0 (hI k)
  have hu'mem : Function.update (Function.update u j (u j + ε / I j)) k (u k - ε / I k) ∈
      actionSet uMin uMax :=
    (Set.update_mem_pi_iff_of_mem ((Set.update_mem_pi_iff_of_mem (i := j) hu).2
      fun _ => ⟨by linarith, by linarith⟩)).2 fun _ => ⟨by linarith, by linarith⟩
  have hcost := auxCost_exchange (r := r) (b := b) (ubar := ubar) (u := u) hI hjk ε
  rcases hle.lt_or_eq with hlt' | heq
  · have := isMinOn_iff.1 hmin _ hu'mem
    rw [hcost] at this
    nlinarith [mul_pos hε0 (sub_pos.2 hlt')]
  · have hmin' : IsMinOn (auxCost r b I ubar) (actionSet uMin uMax)
        (Function.update (Function.update u j (u j + ε / I j)) k (u k - ε / I k)) := by
      refine isMinOn_iff.2 fun v hv => ?_
      rw [hcost, heq, sub_self, mul_zero, sub_zero]
      exact isMinOn_iff.1 hmin v hv
    have hu'j : Function.update (Function.update u j (u j + ε / I j)) k (u k - ε / I k) j =
        u j + ε / I j := by
      rw [Function.update_of_ne hjk, Function.update_self]
    exact not_isMinOn_of_mem_Ioo hr hI hb (hpos.imp_right fun h => h j) hu'mem
      (by rw [hu'j, hj]; exact ⟨by linarith, by linarith⟩) hmin'

/- If `u` is bang-bang, plays `uMin` in some period, and each period at `uMin` has a smaller ratio
`ubar k / I k` than each period at `uMax`, then `u` follows the threshold rule whose threshold is
the largest ratio among the periods at `uMin`. -/
private theorem threshold_of_sup' (hbb : ∀ k, u k = uMin ∨ u k = uMax)
    (hratio : ∀ j k, u j = uMin → u k = uMax → ubar j / I j < ubar k / I k)
    (hL : (Finset.univ.filter fun i => u i = uMin).Nonempty) (k : Fin N) :
    (ubar k / I k ≤ (Finset.univ.filter fun i => u i = uMin).sup' hL (fun i => ubar i / I i) →
        u k = uMin) ∧
      ((Finset.univ.filter fun i => u i = uMin).sup' hL (fun i => ubar i / I i) < ubar k / I k →
        u k = uMax) := by
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · rcases hbb k with h | h
    · exact h
    · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hL (fun i => ubar i / I i)
      have := hratio j k (Finset.mem_filter.1 hj).2 h
      rw [hjeq] at hk
      exact absurd hk (not_le.2 this)
  · rcases hbb k with h | h
    · have := Finset.le_sup' (s := Finset.univ.filter fun i => u i = uMin)
        (f := fun i => ubar i / I i) (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩)
      exact absurd hk (not_lt.2 this)
    · exact h

private theorem exists_threshold_of_isMinOn (hr : 0 < r) (hI : ∀ k, 0 < I k) (hb : 0 ≤ b)
    (hpos : 0 < b ∨ ∀ k, ubar k ≠ 0) (hu : u ∈ actionSet uMin uMax)
    (hmin : IsMinOn (auxCost r b I ubar) (actionSet uMin uMax) u) :
    ∃ lam : ℝ, ∀ k, (ubar k / I k ≤ lam → u k = uMin) ∧ (lam < ubar k / I k → u k = uMax) := by
  have hbb := bangBang_of_isMinOn hr hI hb hpos hu hmin
  by_cases hlt : uMin < uMax
  swap
  · have heq : ∀ k, u k = uMin ∧ u k = uMax := fun k => by
      have := mem_actionSet.1 hu k
      constructor <;> linarith [this.1, this.2, not_lt.1 hlt]
    exact ⟨0, fun k => ⟨fun _ => (heq k).1, fun _ => (heq k).2⟩⟩
  by_cases hL : (Finset.univ.filter fun i => u i = uMin).Nonempty
  · exact ⟨_, threshold_of_sup' hbb
      (fun j k hj hk => ratio_lt_of_isMinOn hr hI hb hpos hu hmin hlt hj hk) hL⟩
  · refine ⟨-(∑ k, |ubar k / I k|) - 1, fun k => ⟨fun hk => ?_, fun _ => ?_⟩⟩
    · have h1 : |ubar k / I k| ≤ ∑ k, |ubar k / I k| :=
        Finset.single_le_sum (fun i _ => abs_nonneg (ubar i / I i)) (Finset.mem_univ k)
      have h2 := neg_abs_le (ubar k / I k)
      linarith
    · rcases hbb k with h | h
      · exact absurd ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩⟩ hL
      · exact h

private theorem eq_thresholdAction {lam : ℝ}
    (h : ∀ k, (ubar k / I k ≤ lam → u k = uMin) ∧ (lam < ubar k / I k → u k = uMax)) :
    u = thresholdAction uMin uMax lam I ubar := by
  funext k
  simp only [thresholdAction]
  split_ifs with hk
  · exact (h k).2 hk
  · exact (h k).1 (not_lt.1 hk)

private theorem thresholdAction_antitone (hu : uMin ≤ uMax) {lam μ : ℝ} (h : lam ≤ μ) :
    thresholdAction uMin uMax μ I ubar ≤ thresholdAction uMin uMax lam I ubar := by
  intro k
  simp only [thresholdAction]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h.trans_lt h1) h2
  · exact hu
  · exact le_rfl

private theorem thresholdAction_mem (hu : uMin ≤ uMax) (lam : ℝ) :
    thresholdAction uMin uMax lam I ubar ∈ actionSet uMin uMax := by
  refine mem_actionSet.2 fun k => ?_
  simp only [thresholdAction]
  split_ifs
  · exact right_mem_Icc.2 hu
  · exact left_mem_Icc.2 hu

private theorem exists_thresholdAction_eq (lam : ℝ) :
    ∃ μ ∈ insert (-(∑ k, |ubar k / I k|) - 1) (Finset.univ.image fun k => ubar k / I k),
      thresholdAction uMin uMax lam I ubar = thresholdAction uMin uMax μ I ubar := by
  by_cases h : ∃ k, ubar k / I k ≤ lam
  · set T := (Finset.univ.filter fun k => ubar k / I k ≤ lam).image fun k => ubar k / I k
    have hT : T.Nonempty := by
      obtain ⟨k, hk⟩ := h
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)⟩
    obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.1 (T.max'_mem hT)
    refine ⟨T.max' hT, Finset.mem_insert_of_mem ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, hjeq⟩
    · have hmax_le : T.max' hT ≤ lam := by rw [← hjeq]; exact (Finset.mem_filter.1 hj).2
      funext k
      simp only [thresholdAction]
      by_cases h1 : lam < ubar k / I k
      · simp only [h1, lt_of_le_of_lt hmax_le h1, ite_true]
      · have : ubar k / I k ≤ T.max' hT := T.le_max' _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ k, not_lt.1 h1⟩))
        simp only [h1, not_lt.2 this, ite_false]
  · push Not at h
    refine ⟨_, Finset.mem_insert_self _ _, ?_⟩
    funext k
    simp only [thresholdAction]
    have h1 : |ubar k / I k| ≤ ∑ k, |ubar k / I k| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (ubar i / I i)) (Finset.mem_univ k)
    have h2 := neg_abs_le (ubar k / I k)
    have h3 : -(∑ k, |ubar k / I k|) - 1 < ubar k / I k := by linarith
    simp only [h k, h3, ite_true]

private theorem encard_isMinOn_le (hr : 0 < r) (hI : ∀ k, 0 < I k) (hb : 0 ≤ b)
    (hpos : 0 < b ∨ ∀ k, ubar k ≠ 0) :
    {u | u ∈ actionSet uMin uMax ∧ IsMinOn (auxCost r b I ubar) (actionSet uMin uMax) u}.encard
      ≤ N + 1 := by
  set C := insert (-(∑ k, |ubar k / I k|) - 1) (Finset.univ.image fun k => ubar k / I k)
  have hsub : {u | u ∈ actionSet uMin uMax ∧ IsMinOn (auxCost r b I ubar) (actionSet uMin uMax) u}
      ⊆ ↑(C.image fun μ => thresholdAction uMin uMax μ I ubar) := by
    rintro u ⟨hu, hmin⟩
    obtain ⟨lam, hlam⟩ := exists_threshold_of_isMinOn hr hI hb hpos hu hmin
    obtain ⟨μ, hμ, hμeq⟩ := exists_thresholdAction_eq (uMin := uMin) (uMax := uMax) (I := I)
      (ubar := ubar) lam
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨μ, hμ, by rw [← hμeq, ← eq_thresholdAction hlam]⟩)
  have h1 := Finset.card_image_le (s := C) (f := fun μ => thresholdAction uMin uMax μ I ubar)
  have h2 := Finset.card_insert_le (-(∑ k, |ubar k / I k|) - 1)
    (Finset.univ.image fun k => ubar k / I k)
  have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin N))) (f := fun k => ubar k / I k)
  rw [Finset.card_univ, Fintype.card_fin] at h3
  calc _ ≤ ((C.image fun μ => thresholdAction uMin uMax μ I ubar : Finset _) : Set _).encard :=
        Set.encard_le_encard hsub
    _ = (C.image fun μ => thresholdAction uMin uMax μ I ubar).card :=
        Set.encard_coe_eq_coe_finsetCard _
    _ ≤ N + 1 := by exact_mod_cast h1.trans (h2.trans (by omega))

private theorem auxCost_update_uMin_lt (hr : 0 < r) (hI : ∀ k, 0 < I k) (hb : 0 < b) {k : Fin N}
    (hk : uMin < u k) (hū : ubar k ≤ 0) :
    auxCost r b I ubar (Function.update u k uMin) < auxCost r b I ubar u := by
  rw [auxCost_update]
  simp only [auxCost]
  have hexp : Real.exp (-(r * ∑ j, u j * I j)) <
      Real.exp (-(r * (∑ j, u j * I j + (uMin - u k) * I k))) := by
    apply Real.exp_lt_exp.2
    have := mul_pos hr (mul_pos (sub_pos.2 hk) (hI k))
    nlinarith
  have := mul_lt_mul_of_pos_left hexp hb
  nlinarith [mul_nonneg (sub_pos.2 hk).le (neg_nonneg.2 hū)]

private theorem auxCost_zero_update_uMax_lt {k : Fin N} (hk : u k < uMax) (hū : 0 < ubar k) :
    auxCost r 0 I ubar (Function.update u k uMax) < auxCost r 0 I ubar u := by
  rw [auxCost_update]
  simp only [auxCost, neg_zero, zero_mul, zero_sub]
  nlinarith [mul_pos (sub_pos.2 hk) hū]

private theorem isCompact_actionSet : IsCompact (actionSet (N := N) uMin uMax) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private theorem continuous_auxCost : Continuous (auxCost (N := N) r b I ubar) := by
  unfold auxCost
  fun_prop

private theorem exists_isMinOn_auxCost (hu : uMin ≤ uMax) :
    ∃ u ∈ actionSet uMin uMax, IsMinOn (auxCost r b I ubar) (actionSet uMin uMax) u :=
  isCompact_actionSet.exists_isMinOn ⟨fun _ => uMin, mem_actionSet.2 fun _ => left_mem_Icc.2 hu⟩
    continuous_auxCost.continuousOn

/- Corollary 1, for `r > 0`, `uMin ≤ uMax`, every `I k > 0` and `b ≥ 0`: some threshold action with
`λ' ∈ {ubar k / I k} ∪ {0}` minimizes the auxiliary cost over `[uMin, uMax]^N`. -/
private theorem exists_candidate_isMinOn (hr : 0 < r) (hu : uMin ≤ uMax) (hI : ∀ k, 0 < I k)
    (hb : 0 ≤ b) :
    ∃ lam ∈ insert (0 : ℝ) (Finset.univ.image fun k => ubar k / I k),
      IsMinOn (auxCost r b I ubar) (actionSet uMin uMax)
        (thresholdAction uMin uMax lam I ubar) := by
  rcases hb.lt_or_eq with hb' | hb0
  · obtain ⟨u, hu', hmin⟩ := exists_isMinOn_auxCost (r := r) (b := b) (I := I) (ubar := ubar) hu
    have hbb := bangBang_of_isMinOn hr hI hb (Or.inl hb') hu' hmin
    by_cases hlt : uMin < uMax
    · by_cases hL : (Finset.univ.filter fun i => u i = uMin).Nonempty
      · refine ⟨(Finset.univ.filter fun i => u i = uMin).sup' hL (fun i => ubar i / I i),
          Finset.mem_insert_of_mem ?_, ?_⟩
        · obtain ⟨j, -, hjeq⟩ := Finset.exists_mem_eq_sup' hL (fun i => ubar i / I i)
          rw [hjeq]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        · convert hmin using 1
          exact (eq_thresholdAction (threshold_of_sup' hbb (fun j k hj hk =>
            ratio_lt_of_isMinOn hr hI hb (Or.inl hb') hu' hmin hlt hj hk) hL)).symm
      · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
        convert hmin using 1
        symm
        apply eq_thresholdAction
        intro k
        have hk : u k = uMax :=
          (hbb k).resolve_left fun h => hL ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩⟩
        refine ⟨fun hk0 => ?_, fun _ => hk⟩
        have hū : ubar k ≤ 0 := by
          have := (div_le_iff₀ (hI k)).1 hk0
          linarith
        exact absurd (isMinOn_iff.1 hmin (Function.update u k uMin)
            ((Set.update_mem_pi_iff_of_mem hu').2 fun _ => left_mem_Icc.2 hu))
          (not_le.2 (auxCost_update_uMin_lt hr hI hb' (hk ▸ hlt) hū))
    · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
      convert hmin using 1
      funext k
      have := mem_actionSet.1 hu' k
      simp only [thresholdAction]
      split_ifs <;> linarith [this.1, this.2, not_lt.1 hlt]
  · subst hb0
    refine ⟨0, Finset.mem_insert_self _ _, isMinOn_iff.2 fun v hv => ?_⟩
    simp only [auxCost, neg_zero, zero_mul, zero_sub, neg_le_neg_iff]
    refine Finset.sum_le_sum fun k _ => ?_
    have hv' := mem_actionSet.1 hv k
    simp only [thresholdAction]
    split_ifs with h
    · have : 0 < ubar k := by
        have := (lt_div_iff₀ (hI k)).1 h
        linarith
      nlinarith [hv'.2]
    · have : ubar k ≤ 0 := by
        have := (div_le_iff₀ (hI k)).1 (not_lt.1 h)
        linarith
      nlinarith [hv'.1]

private theorem exposure_antitone {b' : ℝ} (hb : b < b') (hu₁ : u ∈ actionSet uMin uMax)
    {v : Fin N → ℝ} (hv : v ∈ actionSet uMin uMax)
    (h₁ : IsMinOn (auxCost r b I ubar) (actionSet uMin uMax) u)
    (h₂ : IsMinOn (auxCost r b' I ubar) (actionSet uMin uMax) v) :
    r * ∑ k, v k * I k ≤ r * ∑ k, u k * I k := by
  have e1 := isMinOn_iff.1 h₁ v hv
  have e2 := isMinOn_iff.1 h₂ u hu₁
  simp only [auxCost] at e1 e2
  have : Real.exp (-(r * ∑ k, u k * I k)) ≤ Real.exp (-(r * ∑ k, v k * I k)) := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 hb)]
  have := Real.exp_le_exp.1 this
  linarith

private theorem le_of_le_of_exposure_le (hr : 0 < r) (hI : ∀ k, 0 < I k) {v : Fin N → ℝ}
    (huv : u ≤ v) (hE : r * ∑ k, v k * I k ≤ r * ∑ k, u k * I k) : v ≤ u := by
  have hE' : ∑ k, (v k - u k) * I k ≤ 0 := by
    have := le_of_mul_le_mul_left hE hr
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ (v k - u k) * I k :=
    fun k _ => mul_nonneg (sub_nonneg.2 (huv k)) (hI k).le
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hE' (Finset.sum_nonneg hnn))
  intro k
  have := h0 k (Finset.mem_univ k)
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h (hI k).ne'

/-! ### The exposure value function -/

private theorem exposureValue_le (hu : u ∈ actionSet uMin uMax) {A : ℝ}
    (hA : ∑ k, u k * I k = A / r) :
    exposureValue r uMin uMax I ubar A ≤ ((-∑ k, u k * ubar k : ℝ) : EReal) :=
  iInf₂_le u ⟨hu, hA⟩

private theorem exposureValue_eq_top {A : ℝ}
    (h : ∀ u ∈ actionSet uMin uMax, ∑ k, u k * I k ≠ A / r) :
    exposureValue r uMin uMax I ubar A = ⊤ :=
  iInf_eq_top.2 fun u => iInf_eq_top.2 fun hu => absurd hu.2 (h u hu.1)

private theorem exposureValue_eq (hu : u ∈ actionSet uMin uMax) {A : ℝ}
    (hA : ∑ k, u k * I k = A / r)
    (hmin : ∀ v ∈ actionSet uMin uMax, ∑ k, v k * I k = A / r →
      -∑ k, u k * ubar k ≤ -∑ k, v k * ubar k) :
    exposureValue r uMin uMax I ubar A = ((-∑ k, u k * ubar k : ℝ) : EReal) :=
  le_antisymm (exposureValue_le hu hA)
    (le_iInf₂ fun v hv => EReal.coe_le_coe_iff.2 (hmin v hv.1 hv.2))

private theorem mem_range_of_feasible (hr : 0 < r) (hI : ∀ k, 0 < I k)
    (hu : u ∈ actionSet uMin uMax) {A : ℝ} (hA : ∑ k, u k * I k = A / r) :
    A ∈ Icc (r * uMin * ∑ k, I k) (r * uMax * ∑ k, I k) := by
  obtain ⟨h1, h2⟩ := exposure_mem_Icc hI hu
  rw [hA] at h1 h2
  have hA' : A = r * (A / r) := by field_simp
  constructor
  · rw [hA', mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hr.le
  · rw [hA', mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hr.le

private theorem exists_inner_isMin (hr : 0 < r) (hu : uMin ≤ uMax) (hI : ∀ k, 0 < I k) {A : ℝ}
    (hA : A ∈ Icc (r * uMin * ∑ k, I k) (r * uMax * ∑ k, I k)) :
    ∃ u ∈ actionSet uMin uMax, ∑ k, u k * I k = A / r ∧
      ∀ v ∈ actionSet uMin uMax, ∑ k, v k * I k = A / r →
        -∑ k, u k * ubar k ≤ -∑ k, v k * ubar k := by
  have hne : (actionSet uMin uMax ∩ {v : Fin N → ℝ | ∑ k, v k * I k = A / r}).Nonempty := by
    by_cases hS : ∑ k, I k = 0
    · refine ⟨fun _ => uMin, mem_actionSet.2 fun _ => left_mem_Icc.2 hu, ?_⟩
      rw [hS, mul_zero, mul_zero] at hA
      have hA0 : A = 0 := le_antisymm hA.2 hA.1
      change ∑ k, uMin * I k = A / r
      rw [← Finset.mul_sum, hS, hA0]
      simp
    · have hSpos : 0 < ∑ k, I k :=
        lt_of_le_of_ne (Finset.sum_nonneg fun k _ => (hI k).le) (Ne.symm hS)
      refine ⟨fun _ => A / r / ∑ k, I k, mem_actionSet.2 fun _ => ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hSpos, le_div_iff₀ hr]; nlinarith [hA.1]
      · rw [div_le_iff₀ hSpos, div_le_iff₀ hr]; nlinarith [hA.2]
      · change ∑ k, (A / r / ∑ k', I k') * I k = A / r
        rw [← Finset.mul_sum]
        field_simp
  obtain ⟨u, ⟨hu1, hu2⟩, hmin⟩ := (isCompact_actionSet.inter_right
    (isClosed_eq (f := fun v : Fin N → ℝ => ∑ k, v k * I k) (by fun_prop)
      continuous_const)).exists_isMinOn hne
    (by fun_prop : Continuous fun v : Fin N → ℝ => -∑ k, v k * ubar k).continuousOn
  exact ⟨u, hu1, hu2, fun v hv hvA => isMinOn_iff.1 hmin v ⟨hv, hvA⟩⟩

private theorem composite_le (hr : 0 < r) (hu : u ∈ actionSet uMin uMax) :
    ((-b * Real.exp (-(r * ∑ k, u k * I k)) : ℝ) : EReal) +
        exposureValue r uMin uMax I ubar (r * ∑ k, u k * I k) ≤ (auxCost r b I ubar u : EReal) := by
  have h := exposureValue_le (r := r) (ubar := ubar) hu (A := r * ∑ k, u k * I k)
    (by field_simp)
  calc _ ≤ ((-b * Real.exp (-(r * ∑ k, u k * I k)) : ℝ) : EReal) +
        ((-∑ k, u k * ubar k : ℝ) : EReal) := add_le_add_right h _
    _ = _ := by rw [← EReal.coe_add, auxCost, sub_eq_add_neg]

private theorem composite_cases (hr : 0 < r) (hu : uMin ≤ uMax) (hI : ∀ k, 0 < I k) (A : ℝ) :
    (∃ v ∈ actionSet uMin uMax, r * ∑ k, v k * I k = A ∧
      ((-b * Real.exp (-A) : ℝ) : EReal) + exposureValue r uMin uMax I ubar A =
        (auxCost r b I ubar v : EReal)) ∨
    ((-b * Real.exp (-A) : ℝ) : EReal) + exposureValue r uMin uMax I ubar A = ⊤ := by
  by_cases hA : A ∈ Icc (r * uMin * ∑ k, I k) (r * uMax * ∑ k, I k)
  · obtain ⟨v, hv, hvA, hmin⟩ := exists_inner_isMin (ubar := ubar) hr hu hI hA
    have hrv : r * ∑ k, v k * I k = A := by rw [hvA]; field_simp
    refine Or.inl ⟨v, hv, hrv, ?_⟩
    rw [exposureValue_eq hv hvA hmin, ← EReal.coe_add, auxCost, hrv, sub_eq_add_neg]
  · right
    rw [exposureValue_eq_top fun v hv hvA => hA (mem_range_of_feasible hr hI hv hvA),
      EReal.coe_add_top]

/- For `uMin ≤ uMax`, the Lagrangian dual function of the exposure problem at the price `lam` and
the exposure level `c` (proof only); `dualValue_le` shows that it bounds the exposure problem from
below. -/
private noncomputable def dualValue (uMin uMax lam : ℝ) (I ubar : Fin N → ℝ) (c : ℝ) : ℝ :=
  -(lam * c) - ∑ k, max (uMin * (ubar k - lam * I k)) (uMax * (ubar k - lam * I k))

private theorem dualValue_le (hu : u ∈ actionSet uMin uMax) (lam : ℝ) :
    dualValue uMin uMax lam I ubar (∑ k, u k * I k) ≤ -∑ k, u k * ubar k := by
  have key : ∀ k, u k * (ubar k - lam * I k) ≤
      max (uMin * (ubar k - lam * I k)) (uMax * (ubar k - lam * I k)) := by
    intro k
    have huk := mem_actionSet.1 hu k
    rcases le_total 0 (ubar k - lam * I k) with h | h
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_right huk.2 h)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_right huk.1 h)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => key k
  have hid : ∑ k, u k * (ubar k - lam * I k) = ∑ k, u k * ubar k - lam * ∑ k, u k * I k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [dualValue]
  linarith

/- A permutation that lists the periods in non-increasing order of `ubar k / I k`. -/
private noncomputable def sortPerm (I ubar : Fin N → ℝ) : Equiv.Perm (Fin N) :=
  Tuple.sort fun k => -(ubar k / I k)

private theorem ratio_sortPerm_antitone :
    Antitone fun i => ubar (sortPerm I ubar i) / I (sortPerm I ubar i) := by
  intro i j hij
  have := Tuple.monotone_sort (fun k => -(ubar k / I k)) hij
  simp only [Function.comp_apply] at this
  simp only [sortPerm]
  linarith

private noncomputable def prefixSum (I ubar : Fin N → ℝ) (j : ℕ) : ℝ :=
  ∑ i : Fin N, if (i : ℕ) < j then I (sortPerm I ubar i) else 0

private noncomputable def breakpoint (uMin uMax : ℝ) (I ubar : Fin N → ℝ) (j : ℕ) : ℝ :=
  uMin * ∑ k, I k + (uMax - uMin) * prefixSum I ubar j

private theorem prefixSum_zero : prefixSum (N := N) I ubar 0 = 0 := by
  simp [prefixSum]

private theorem prefixSum_last : prefixSum (N := N) I ubar N = ∑ k, I k := by
  simp only [prefixSum, Fin.is_lt, ite_true]
  exact Equiv.sum_comp (sortPerm I ubar) I

private theorem sum_lt_succ (x : Fin N → ℝ) (j : Fin N) :
    ∑ k : Fin N, (if (k : ℕ) < (j : ℕ) + 1 then x k else 0) =
      (∑ k : Fin N, if (k : ℕ) < j then x k else 0) + x j := by
  have h : ∀ i : Fin N, (if (i : ℕ) < j + 1 then x i else 0) =
      (if (i : ℕ) < j then x i else 0) + if i = j then x i else 0 := by
    intro i
    by_cases h1 : (i : ℕ) < j
    · have h2 : i ≠ j := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      simp [h1, h2, Nat.lt_succ_of_lt h1]
    · by_cases h2 : i = j
      · subst h2; simp
      · have h3 : ¬ (i : ℕ) < j + 1 := by
          have : (i : ℕ) ≠ j := fun h => h2 (Fin.ext h)
          omega
        simp [h1, h2, h3]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem prefixSum_succ (j : Fin N) :
    prefixSum I ubar (j + 1) = prefixSum I ubar j + I (sortPerm I ubar j) :=
  sum_lt_succ (fun i => I (sortPerm I ubar i)) j

private theorem prefixSum_mono (hI : ∀ k, 0 < I k) : Monotone (prefixSum (N := N) I ubar) := by
  intro j j' hjj'
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : (i : ℕ) < j
  · simp [h, lt_of_lt_of_le h hjj']
  · simp only [h, ite_false]
    split_ifs
    · exact (hI _).le
    · exact le_rfl

/- The greedy action of the exposure problem for the exposure level `c` on the `j`-th piece: the
periods before `j` in sorted order at `uMax`, the `j`-th at
`uMin + (c - breakpoint j) / I (sortPerm j)`, and the others at `uMin`. For `uMin ≤ uMax`, every
`I k > 0` and `c` between the `j`-th and `(j + 1)`-th breakpoints it lies in `[uMin, uMax]^N`
(`greedy_mem`). -/
private noncomputable def greedy (uMin uMax : ℝ) (I ubar : Fin N → ℝ) (j : Fin N) (c : ℝ) :
    Fin N → ℝ := fun k =>
  if ((sortPerm I ubar).symm k : ℕ) < j then uMax
  else if (sortPerm I ubar).symm k = j then
    uMin + (c - breakpoint uMin uMax I ubar j) / I (sortPerm I ubar j)
  else uMin

private theorem greedy_sortPerm (j : Fin N) (c : ℝ) (i : Fin N) :
    greedy uMin uMax I ubar j c (sortPerm I ubar i) =
      if (i : ℕ) < j then uMax
      else if i = j then uMin + (c - breakpoint uMin uMax I ubar j) / I (sortPerm I ubar j)
      else uMin := by
  simp only [greedy, Equiv.symm_apply_apply]

private theorem greedy_mem (hu : uMin ≤ uMax) (hI : ∀ k, 0 < I k) (j : Fin N) {c : ℝ}
    (hc : c ∈ Icc (breakpoint uMin uMax I ubar j) (breakpoint uMin uMax I ubar (j + 1))) :
    greedy uMin uMax I ubar j c ∈ actionSet uMin uMax := by
  refine mem_actionSet.2 fun k => ?_
  obtain ⟨i, rfl⟩ := (sortPerm I ubar).surjective k
  rw [greedy_sortPerm]
  have hIj := hI (sortPerm I ubar j)
  have hstep : breakpoint uMin uMax I ubar (j + 1) - breakpoint uMin uMax I ubar j =
      (uMax - uMin) * I (sortPerm I ubar j) := by
    simp only [breakpoint, prefixSum_succ]; ring
  split_ifs
  · exact right_mem_Icc.2 hu
  · constructor
    · have : 0 ≤ (c - breakpoint uMin uMax I ubar j) / I (sortPerm I ubar j) :=
        div_nonneg (by linarith [hc.1]) hIj.le
      linarith
    · have : (c - breakpoint uMin uMax I ubar j) / I (sortPerm I ubar j) ≤ uMax - uMin := by
        rw [div_le_iff₀ hIj]; linarith [hc.2]
      linarith
  · exact left_mem_Icc.2 hu

private theorem greedy_exposure (hI : ∀ k, 0 < I k) (j : Fin N) (c : ℝ) :
    ∑ k, greedy uMin uMax I ubar j c k * I k = c := by
  rw [← Equiv.sum_comp (sortPerm I ubar)]
  have hIj := (hI (sortPerm I ubar j)).ne'
  have h : ∀ i : Fin N, greedy uMin uMax I ubar j c (sortPerm I ubar i) * I (sortPerm I ubar i) =
      uMin * I (sortPerm I ubar i) + (uMax - uMin) *
        (if (i : ℕ) < j then I (sortPerm I ubar i) else 0) +
        if i = j then c - breakpoint uMin uMax I ubar j else 0 := by
    intro i
    rw [greedy_sortPerm]
    by_cases h1 : (i : ℕ) < j
    · have h2 : i ≠ j := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      simp only [h1, h2, ite_true, ite_false]; ring
    · by_cases h2 : i = j
      · subst h2; simp only [h1, ite_true, ite_false]; field_simp; ring
      · simp only [h1, h2, ite_false]; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum]
  rw [Equiv.sum_comp (sortPerm I ubar) I]
  simp only [breakpoint, prefixSum]
  ring

private theorem greedy_value (hu : uMin ≤ uMax) (hI : ∀ k, 0 < I k) (j : Fin N) (c : ℝ) :
    -∑ k, greedy uMin uMax I ubar j c k * ubar k =
      dualValue uMin uMax (ubar (sortPerm I ubar j) / I (sortPerm I ubar j)) I ubar c := by
  set lam := ubar (sortPerm I ubar j) / I (sortPerm I ubar j)
  have hslack : ∀ i : Fin N,
      greedy uMin uMax I ubar j c (sortPerm I ubar i) *
          (ubar (sortPerm I ubar i) - lam * I (sortPerm I ubar i)) =
        max (uMin * (ubar (sortPerm I ubar i) - lam * I (sortPerm I ubar i)))
          (uMax * (ubar (sortPerm I ubar i) - lam * I (sortPerm I ubar i))) := by
    intro i
    have hIi := hI (sortPerm I ubar i)
    have hw : ubar (sortPerm I ubar i) - lam * I (sortPerm I ubar i) =
        I (sortPerm I ubar i) * (ubar (sortPerm I ubar i) / I (sortPerm I ubar i) - lam) := by
      field_simp
    rw [greedy_sortPerm]
    by_cases h1 : (i : ℕ) < j
    · have hle : lam ≤ ubar (sortPerm I ubar i) / I (sortPerm I ubar i) :=
        ratio_sortPerm_antitone (Fin.le_iff_val_le_val.2 h1.le)
      have hnn : 0 ≤ ubar (sortPerm I ubar i) - lam * I (sortPerm I ubar i) := by
        rw [hw]; exact mul_nonneg hIi.le (sub_nonneg.2 hle)
      simp only [h1, ite_true]
      exact (max_eq_right (mul_le_mul_of_nonneg_right hu hnn)).symm
    · by_cases h2 : i = j
      · subst h2
        have h0 : ubar (sortPerm I ubar i) - lam * I (sortPerm I ubar i) = 0 := by
          simp only [lam]; field_simp; ring
        simp [h0]
      · have hlt : j < i := by
          rcases lt_or_gt_of_ne h2 with h | h
          · exact absurd (Fin.lt_def.1 h) h1
          · exact h
        have hle : ubar (sortPerm I ubar i) / I (sortPerm I ubar i) ≤ lam :=
          ratio_sortPerm_antitone hlt.le
        have hnp : ubar (sortPerm I ubar i) - lam * I (sortPerm I ubar i) ≤ 0 := by
          rw [hw]; exact mul_nonpos_of_nonneg_of_nonpos hIi.le (sub_nonpos.2 hle)
        simp only [h1, h2, ite_false]
        exact (max_eq_left (mul_le_mul_of_nonpos_right hu hnp)).symm
  have hexp := greedy_exposure (uMin := uMin) (uMax := uMax) (ubar := ubar) hI j c
  have hsum : ∑ k, greedy uMin uMax I ubar j c k * (ubar k - lam * I k) =
      ∑ k, max (uMin * (ubar k - lam * I k)) (uMax * (ubar k - lam * I k)) := by
    rw [← Equiv.sum_comp (sortPerm I ubar), ← Equiv.sum_comp (sortPerm I ubar)
      (fun k => max (uMin * (ubar k - lam * I k)) (uMax * (ubar k - lam * I k)))]
    exact Finset.sum_congr rfl fun i _ => hslack i
  have hid : ∑ k, greedy uMin uMax I ubar j c k * (ubar k - lam * I k) =
      ∑ k, greedy uMin uMax I ubar j c k * ubar k -
        lam * ∑ k, greedy uMin uMax I ubar j c k * I k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [dualValue]
  rw [hexp] at hid
  linarith

private theorem breakpoint_zero : breakpoint (N := N) uMin uMax I ubar 0 = uMin * ∑ k, I k := by
  simp [breakpoint, prefixSum_zero]

private theorem breakpoint_last : breakpoint (N := N) uMin uMax I ubar N = uMax * ∑ k, I k := by
  simp only [breakpoint, prefixSum_last]; ring

private theorem breakpoint_mono (hu : uMin ≤ uMax) (hI : ∀ k, 0 < I k) :
    Monotone (breakpoint (N := N) uMin uMax I ubar) := fun _ _ h => by
  simp only [breakpoint]
  have := prefixSum_mono (ubar := ubar) hI h
  nlinarith

private theorem exists_piece (hN : 0 < N) {c : ℝ}
    (hc : c ∈ Icc (breakpoint uMin uMax I ubar 0) (breakpoint uMin uMax I ubar N)) :
    ∃ j : Fin N, c ∈ Icc (breakpoint uMin uMax I ubar j) (breakpoint uMin uMax I ubar (j + 1)) := by
  set S := Finset.univ.filter fun j : Fin N => breakpoint uMin uMax I ubar j ≤ c
  have hS : S.Nonempty := ⟨⟨0, hN⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc.1⟩⟩
  refine ⟨S.max' hS, (Finset.mem_filter.1 (S.max'_mem hS)).2, ?_⟩
  by_cases h : ((S.max' hS : Fin N) : ℕ) + 1 < N
  · by_contra hlt
    rw [not_le] at hlt
    have hmem : (⟨_, h⟩ : Fin N) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt.le⟩
    have := S.le_max' _ hmem
    rw [Fin.le_def] at this
    simp at this
  · have : ((S.max' hS : Fin N) : ℕ) + 1 = N := by have := (S.max' hS).is_lt; omega
    rw [this]; exact hc.2

private theorem univ_nonempty_of_pos (hN : 0 < N) : (Finset.univ : Finset (Fin N)).Nonempty :=
  ⟨⟨0, hN⟩, Finset.mem_univ _⟩

private theorem sup'_dualValue_eq (hu : uMin ≤ uMax) (hI : ∀ k, 0 < I k)
    (hN : (Finset.univ : Finset (Fin N)).Nonempty) (j : Fin N) {c : ℝ}
    (hc : c ∈ Icc (breakpoint uMin uMax I ubar j) (breakpoint uMin uMax I ubar (j + 1))) :
    Finset.univ.sup' hN (fun i => dualValue uMin uMax (ubar i / I i) I ubar c) =
      dualValue uMin uMax (ubar (sortPerm I ubar j) / I (sortPerm I ubar j)) I ubar c := by
  have hg := greedy_mem hu hI j hc
  have hgE := greedy_exposure (uMin := uMin) (uMax := uMax) (ubar := ubar) hI j c
  have hgV := greedy_value (uMin := uMin) (uMax := uMax) (ubar := ubar) hu hI j c
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    have := dualValue_le (I := I) (ubar := ubar) hg (ubar i / I i)
    rw [hgE] at this
    linarith
  · exact Finset.le_sup' (fun i => dualValue uMin uMax (ubar i / I i) I ubar c)
      (Finset.mem_univ (sortPerm I ubar j))

private theorem exposureValue_eq_sup' (hr : 0 < r) (hu : uMin ≤ uMax) (hI : ∀ k, 0 < I k)
    (hN : 0 < N) {A : ℝ} (hA : A ∈ Icc (r * uMin * ∑ k, I k) (r * uMax * ∑ k, I k)) :
    exposureValue r uMin uMax I ubar A =
      ((Finset.univ.sup' (univ_nonempty_of_pos hN)
        fun i => dualValue uMin uMax (ubar i / I i) I ubar (A / r) : ℝ) : EReal) := by
  have hc : A / r ∈ Icc (breakpoint uMin uMax I ubar 0) (breakpoint uMin uMax I ubar N) := by
    rw [breakpoint_zero, breakpoint_last]
    constructor
    · rw [le_div_iff₀ hr]; nlinarith [hA.1]
    · rw [div_le_iff₀ hr]; nlinarith [hA.2]
  obtain ⟨j, hj⟩ := exists_piece hN hc
  have hg := greedy_mem hu hI j hj
  have hgE := greedy_exposure (uMin := uMin) (uMax := uMax) (ubar := ubar) hI j (A / r)
  have hgV := greedy_value (uMin := uMin) (uMax := uMax) (ubar := ubar) hu hI j (A / r)
  rw [exposureValue_eq hg hgE (fun v hv hvA => by rw [hgV, ← hvA]; exact dualValue_le hv _),
    sup'_dualValue_eq hu hI (univ_nonempty_of_pos hN) j hj, hgV]

/- Item 3 of the page in corrected form, for `r > 0`, `uMin ≤ uMax` and every `I k > 0`: on
`[A_m, A_M]` the exposure value function equals a real function that is continuous, convex, affine
on each piece of a monotone subdivision into at most `N` pieces, and antitone when every
`ubar k ≥ 0` (the page states "non-increasing" without that hypothesis). -/
private theorem exposureValue_shape (hr : 0 < r) (hu : uMin ≤ uMax) (hI : ∀ k, 0 < I k) :
    ∃ φ : ℝ → ℝ,
      (∀ A ∈ Icc (r * uMin * ∑ k, I k) (r * uMax * ∑ k, I k),
        exposureValue r uMin uMax I ubar A = (φ A : EReal)) ∧
      ContinuousOn φ (Icc (r * uMin * ∑ k, I k) (r * uMax * ∑ k, I k)) ∧
      ConvexOn ℝ (Icc (r * uMin * ∑ k, I k) (r * uMax * ∑ k, I k)) φ ∧
      ((∀ k, 0 ≤ ubar k) → AntitoneOn φ (Icc (r * uMin * ∑ k, I k) (r * uMax * ∑ k, I k))) ∧
      ∃ p ≤ N, ∃ a : Fin (p + 1) → ℝ, Monotone a ∧ a 0 = r * uMin * ∑ k, I k ∧
        a (Fin.last p) = r * uMax * ∑ k, I k ∧
        ∀ j : Fin p, ∃ α β : ℝ, ∀ A ∈ Icc (a j.castSucc) (a j.succ), φ A = α * A + β := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    refine ⟨fun _ => 0, fun A hA => ?_, continuousOn_const, convexOn_const _ (convex_Icc _ _),
      fun _ => antitoneOn_const, 0, le_rfl, fun _ => 0, monotone_const, by simp, by simp,
      fun j => j.elim0⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Set.Icc_self,
      mem_singleton_iff] at hA
    subst hA
    rw [exposureValue_eq (u := fun _ => uMin) (mem_actionSet.2 fun k => k.elim0) (by simp)
      (fun v _ _ => by simp)]
    simp
  set hne : (Finset.univ : Finset (Fin N)).Nonempty := univ_nonempty_of_pos hN
  set φ : ℝ → ℝ := fun A =>
    Finset.univ.sup' hne fun i => dualValue uMin uMax (ubar i / I i) I ubar (A / r)
  have haff : ∀ (lam a b x y : ℝ), a + b = 1 →
      dualValue uMin uMax lam I ubar ((a * x + b * y) / r) =
        a * dualValue uMin uMax lam I ubar (x / r) +
          b * dualValue uMin uMax lam I ubar (y / r) := by
    intro lam a b x y hab
    simp only [dualValue]
    linear_combination
      (∑ k, max (uMin * (ubar k - lam * I k)) (uMax * (ubar k - lam * I k))) * hab
  refine ⟨φ, fun A hA => exposureValue_eq_sup' hr hu hI hN hA, ?_, ?_, ?_, ?_⟩
  · refine (Continuous.finset_sup'_apply hne fun i _ => ?_).continuousOn
    unfold dualValue
    fun_prop
  · refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, φ]
    refine Finset.sup'_le _ _ fun i _ => ?_
    rw [haff _ a b x y hab]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i => dualValue uMin uMax (ubar i / I i)
        I ubar (x / r)) (Finset.mem_univ i)) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i => dualValue uMin uMax (ubar i / I i)
        I ubar (y / r)) (Finset.mem_univ i)) hb)
  · intro hū x _ y _ hxy
    simp only [φ]
    refine Finset.sup'_le _ _ fun i _ => le_trans ?_ (Finset.le_sup'
      (fun i => dualValue uMin uMax (ubar i / I i) I ubar (x / r)) (Finset.mem_univ i))
    have hlam : 0 ≤ ubar i / I i := div_nonneg (hū i) (hI i).le
    have hxy' : x / r ≤ y / r := div_le_div_of_nonneg_right hxy hr.le
    simp only [dualValue]
    nlinarith
  · refine ⟨N, le_rfl, fun j => r * breakpoint uMin uMax I ubar j, fun j j' h =>
      mul_le_mul_of_nonneg_left (breakpoint_mono hu hI (Fin.le_def.1 h)) hr.le, ?_, ?_, ?_⟩
    · simp only [Fin.val_zero, breakpoint_zero]; ring
    · simp only [Fin.val_last, breakpoint_last]; ring
    · intro j
      refine ⟨-(ubar (sortPerm I ubar j) / I (sortPerm I ubar j)) / r,
        -∑ k, max (uMin * (ubar k - ubar (sortPerm I ubar j) / I (sortPerm I ubar j) * I k))
          (uMax * (ubar k - ubar (sortPerm I ubar j) / I (sortPerm I ubar j) * I k)),
        fun A hA => ?_⟩
      have hc : A / r ∈
          Icc (breakpoint uMin uMax I ubar j) (breakpoint uMin uMax I ubar (j + 1)) := by
        simp only [Fin.val_castSucc, Fin.val_succ] at hA
        constructor
        · rw [le_div_iff₀ hr]; linarith [hA.1]
        · rw [div_le_iff₀ hr]; linarith [hA.2]
      simp only [φ]
      rw [sup'_dualValue_eq hu hI hne j hc]
      simp only [dualValue]
      ring

/-! ### The reduction of the cost `J_i` -/

private theorem piecewiseAction_eq {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (u : Fin N → ℝ)
    {k : Fin N} {τ : ℝ} (hτ : τ ∈ Ico (t k.castSucc) (t k.succ)) :
    piecewiseAction t u τ = u k := by
  unfold piecewiseAction
  rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hτ _
  · intro k' _ hk'
    apply Set.indicator_of_notMem
    intro hτ'
    rcases lt_or_gt_of_ne hk' with h | h
    · have : t k'.succ ≤ t k.castSucc := ht.monotone (Fin.succ_le_castSucc_iff.2 h)
      linarith [hτ.1, hτ'.2]
    · have : t k.succ ≤ t k'.castSucc := ht.monotone (Fin.succ_le_castSucc_iff.2 h)
      linarith [hτ.2, hτ'.1]
  · intro h; exact absurd (Finset.mem_univ k) h

/- For `a < b`, `S` continuous on `[a, b]`, and `g` integrable on `[a, b]` and continuous on
`(a, b)`: if `Ṡ = -c S g` on `(a, b)`, then `S b = S a e^{-c ∫_a^b g}`. -/
private theorem susceptible_piece {S g : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hS : ContinuousOn S (Icc a b)) (hg : IntervalIntegrable g volume a b)
    (hgc : ContinuousOn g (Ioo a b)) (hd : ∀ τ ∈ Ioo a b, HasDerivAt S (-(c * S τ * g τ)) τ) :
    S b = S a * Real.exp (-(c * ∫ τ in a..b, g τ)) := by
  have hint : IntegrableOn g (uIcc a b) volume := by
    rw [uIcc_of_le hab.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).1 hg
  have hFc : ContinuousOn (fun x => ∫ τ in a..x, g τ) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval hint
    rwa [uIcc_of_le hab.le] at this
  have hFd : ∀ τ ∈ Ioo a b, HasDerivAt (fun x => ∫ τ in a..x, g τ) (g τ) τ := by
    intro τ hτ
    refine intervalIntegral.integral_hasDerivAt_right (hg.mono_set ?_)
      (hgc.stronglyMeasurableAtFilter isOpen_Ioo τ hτ) (hgc.continuousAt (isOpen_Ioo.mem_nhds hτ))
    rw [uIcc_of_le hab.le, uIcc_of_le hτ.1.le]
    exact Icc_subset_Icc le_rfl hτ.2.le
  set Φ : ℝ → ℝ := fun x => S x * Real.exp (c * ∫ τ in a..x, g τ)
  have hΦc : ContinuousOn Φ (Icc a b) :=
    hS.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hFc))
  have hΦd : ∀ τ ∈ Ioo a b, HasDerivAt Φ 0 τ := by
    intro τ hτ
    have := (hd τ hτ).mul (HasDerivAt.exp ((hFd τ hτ).const_mul c))
    convert this using 1
    ring
  obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope Φ (fun _ => 0) hab hΦc hΦd
  have hΦ : Φ b = Φ a := by
    have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
    field_simp at hξ
    linarith
  simp only [Φ, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one] at hΦ
  rw [← hΦ, mul_assoc, ← Real.exp_add]
  simp

private theorem susceptible_last {t : Fin (N + 1) → ℝ} (ht : StrictMono t) {S g : ℝ → ℝ}
    {u : Fin N → ℝ} (hS : ContinuousOn S (Icc (t 0) (t (Fin.last N))))
    (hg : ∀ k : Fin N, IntervalIntegrable g volume (t k.castSucc) (t k.succ))
    (hgc : ∀ k : Fin N, ContinuousOn g (Ioo (t k.castSucc) (t k.succ)))
    (hd : ∀ k : Fin N, ∀ τ ∈ Ioo (t k.castSucc) (t k.succ),
      HasDerivAt S (-(r * piecewiseAction t u τ * S τ * g τ)) τ) :
    ∀ j : Fin (N + 1), S (t j) = S (t 0) * Real.exp (-(r * ∑ k : Fin N,
      if (k : ℕ) < j then u k * ∫ τ in t k.castSucc..t k.succ, g τ else 0)) := by
  intro j
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hsub : Icc (t j.castSucc) (t j.succ) ⊆ Icc (t 0) (t (Fin.last N)) :=
      Icc_subset_Icc (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _))
    have hpiece := susceptible_piece (S := S) (g := g) (c := r * u j)
      (ht Fin.castSucc_lt_succ) (hS.mono hsub) (hg j) (hgc j) (fun τ hτ => by
        rw [← piecewiseAction_eq ht u (Ioo_subset_Ico_self hτ)]
        exact hd j τ hτ)
    rw [hpiece, ih, mul_assoc, ← Real.exp_add, Fin.val_succ, Fin.val_castSucc,
      sum_lt_succ (fun k => u k * ∫ τ in t k.castSucc..t k.succ, g τ) j]
    congr 2
    ring

private theorem integral_piecewiseAction_mul {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (u : Fin N → ℝ) {h : ℝ → ℝ}
    (hh : ∀ k : Fin N, IntervalIntegrable h volume (t k.castSucc) (t k.succ)) :
    ∫ τ in t 0..t (Fin.last N), piecewiseAction t u τ * h τ =
      ∑ k, u k * ∫ τ in t k.castSucc..t k.succ, h τ := by
  have hEq : ∀ k : Fin N, EqOn (fun τ => piecewiseAction t u τ * h τ) (fun τ => u k * h τ)
      (Ioo (t k.castSucc) (t k.succ)) := fun k τ hτ => by
    simp only [piecewiseAction_eq ht u (Ioo_subset_Ico_self hτ)]
  have hle : ∀ k : Fin N, t k.castSucc ≤ t k.succ := fun k => (ht Fin.castSucc_lt_succ).le
  have hint : ∀ k : Fin N, IntervalIntegrable (fun τ => piecewiseAction t u τ * h τ) volume
      (t k.castSucc) (t k.succ) := by
    intro k
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (hle k)]
    exact IntegrableOn.congr_fun
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le (hle k)).1 (hh k)).const_mul (u k))
      (hEq k).symm measurableSet_Ioo
  -- Mathlib's sum over adjacent intervals, indexed by `ℕ`
  let a : ℕ → ℝ := fun k => if h : k < N + 1 then t ⟨k, h⟩ else 0
  have ha : ∀ k : Fin (N + 1), a k = t k := fun k => by
    simp only [a]
    split_ifs with hk
    · rfl
    · exact absurd k.is_lt hk
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun τ => piecewiseAction t u τ * h τ) (a := a) (n := N) fun k hk => by
      simpa only [← ha, Fin.val_castSucc, Fin.val_succ] using hint ⟨k, hk⟩
  rw [← Fin.sum_univ_eq_sum_range (fun k => ∫ x in a k..a (k + 1),
    piecewiseAction t u x * h x)] at hsum
  have hsum' : ∫ τ in t 0..t (Fin.last N), piecewiseAction t u τ * h τ =
      ∑ k : Fin N, ∫ τ in t k.castSucc..t k.succ, piecewiseAction t u τ * h τ := by
    simpa only [← ha, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last] using hsum.symm
  rw [hsum']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_congr_Ioo_of_le (hle k) (hEq k),
    intervalIntegral.integral_const_mul]

end Proofs

/-- **Bang-bang threshold best responses in the social distancing game.** Fix one player, `N`
decision intervals, an infection rate `r > 0`, action bounds `uMin ≤ uMax` and the aggregates of
the intervals as data: `I k = I^f_k > 0` and `ubar k = ū_k`. Write `U = [uMin, uMax]^N`
(`actionSet`), `J̃_b = auxCost r b I ubar`, `f = exposureValue r uMin uMax I ubar`,
`A_m = r * uMin * ∑ k, I k` and `A_M = r * uMax * ∑ k, I k`. Then:

* **Reduction of `J_i`.** Let `t_0 < ⋯ < t_N` be decision times, `s > 0`, and `IfF`, `ubarF`
  time functions with `I k = ∫_{t_k}^{t_{k+1}} IfF` and `ubar k = ∫_{t_k}^{t_{k+1}} ubarF`, both
  integrable on each `[t_k, t_{k+1}]` and `IfF` continuous on each `(t_k, t_{k+1})`. Let each
  `u ∈ U` have a function `S u`, continuous on `[t_0, t_N]`, with `S u t_0 = S₀`, that solves
  `Ṡ(τ) = -r u(τ) S(τ) IfF(τ)` on each `(t_k, t_{k+1})`, where `u(τ) = piecewiseAction t u τ` is
  `u k` on `[t_k, t_{k+1})`. Then for `u ∈ U`: `S u t_N = S₀ exp(-r ∫_{t_0}^{t_N} u IfF)`, that
  integral is `∑ k, u k * I k`, and `G (1 - S u t_N) - s ∫_{t_0}^{t_N} u ubarF = G + s J̃_b(u)`
  with `b = S₀ G / s`; and `u ∈ U` minimizes this cost over `U` iff it minimizes `J̃_b`.
* **(1)** If `0 ≤ b` and (`0 < b` or every `ubar k ≠ 0`), every minimizer `u ∈ U` of `J̃_b`
  over `U` has every `u k ∈ {uMin, uMax}`.
* **(2)** For every `b`, `⨅ u ∈ U, J̃_b u = ⨅ A, (-b e^{-A} + f A)` in `EReal`, and `u ∈ U`
  minimizes `J̃_b` over `U` iff some `A` minimizes `A ↦ -b e^{-A} + f A` over `ℝ` with
  `∑ k, u k * I k = A / r` and `f A = -∑ k, u k * ubar k`.
* **(3)** `f A = ⊤` for `A ∉ [A_m, A_M]`, and there is `φ : ℝ → ℝ` with `f = φ` on `[A_m, A_M]`
  that is continuous and convex on `[A_m, A_M]`, antitone there when every `ubar k ≥ 0`, and
  affine on each `[a_j, a_{j+1}]` for some `p ≤ N` and monotone `a_0 ≤ ⋯ ≤ a_p` with `a_0 = A_m`
  and `a_p = A_M`.
* **(4)** Under the hypotheses of (1), the set of minimizers in `U` has at most `N + 1` elements.
* **(5)** Under the hypotheses of (1), for every minimizer `u ∈ U` there is `λ'` with `u k = uMin`
  whenever `ubar k / I k ≤ λ'` and `u k = uMax` whenever `λ' < ubar k / I k`.
* **(Corollary 1)** If `0 ≤ b`, then for `λ'` in `Λ = {ubar k / I k} ∪ {0}` such that
  `J̃_b (thresholdAction uMin uMax λ' I ubar) ≤ J̃_b (thresholdAction uMin uMax μ I ubar)` for
  every `μ ∈ Λ`, the action `thresholdAction uMin uMax λ' I ubar` lies in `U` and minimizes
  `J̃_b` over `U`.
* **(Proposition 2)** If `0 ≤ b₁ < b₂` and `u₁, u₂ ∈ U` minimize `J̃_{b₁}` and `J̃_{b₂}` over
  `U`, then `r ∑ k, u₂ k * I k ≤ r ∑ k, u₁ k * I k` and `u₂ ≤ u₁` coordinatewise. If `u₁, u₂ ∈ U`
  both minimize `J̃_b` and the hypotheses of (1) hold, then `u₁ ≤ u₂` or `u₂ ≤ u₁`.

The hypothesis of (1), (4), (5) and the comparability is needed: for `b = 0`, `uMin < uMax` and
some `ubar k = 0`, `J̃_b` does not depend on `u k`, so changing the `k`-th entry of a minimizer
within `[uMin, uMax]` gives another minimizer, and (1), (4) and (5) fail; with two such periods
`j ≠ k`, the minimizers that play `uMin` at `j` and `uMax` at `k`, and the reverse, are not
comparable. In the source's model `κ > 0` and `u_m > 0`, so every `ū_k > 0`; this gives that
hypothesis and the hypothesis of the antitone clause of (3).

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, Dynamic Games and Applications 12
(2022), 214–236: Equations (1), (6) and (7), Assumption 2 and the remark before Equation (8) for
the reduction; Equations (9) and (10) and Proposition 1 for (1)–(5), including in (3) that
`f = ∞` outside `[A_m, A_M]` and that `f` has at most `N` affine pieces; Corollary 1;
Proposition 2. The cases with some `ubar k ≤ 0`, the hypotheses "`0 < b` or every `ubar k ≠ 0`"
and "every `ubar k ≥ 0`", and the regularity hypotheses on `IfF` and `ubarF`: not stated in the
cited source, which takes `κ`, `u_m` and `u_M` positive, so that every `ū_k > 0`. Reading
"piecewise affine with at most `N` pieces" as a monotone subdivision of `[A_m, A_M]` into
`p ≤ N` intervals with `f` affine on each: standard. -/
theorem bestResponse_bangBang_threshold {r uMin uMax : ℝ} {I ubar : Fin N → ℝ} (hr : 0 < r)
    (hu : uMin ≤ uMax) (hI : ∀ k, 0 < I k) :
    -- the reduction of the cost `J_i` to the auxiliary cost
    (∀ (t : Fin (N + 1) → ℝ) (ubarF IfF : ℝ → ℝ) (G s S₀ : ℝ) (S : (Fin N → ℝ) → ℝ → ℝ),
      StrictMono t → 0 < s →
      (∀ k : Fin N, I k = ∫ τ in t k.castSucc..t k.succ, IfF τ) →
      (∀ k : Fin N, ubar k = ∫ τ in t k.castSucc..t k.succ, ubarF τ) →
      (∀ k : Fin N, ContinuousOn IfF (Ioo (t k.castSucc) (t k.succ))) →
      (∀ k : Fin N, IntervalIntegrable IfF volume (t k.castSucc) (t k.succ)) →
      (∀ k : Fin N, IntervalIntegrable ubarF volume (t k.castSucc) (t k.succ)) →
      (∀ u ∈ actionSet uMin uMax, S u (t 0) = S₀ ∧
        ContinuousOn (S u) (Icc (t 0) (t (Fin.last N))) ∧
        ∀ k : Fin N, ∀ τ ∈ Ioo (t k.castSucc) (t k.succ),
          HasDerivAt (S u) (-(r * piecewiseAction t u τ * S u τ * IfF τ)) τ) →
      (∀ u ∈ actionSet uMin uMax,
        S u (t (Fin.last N)) =
          S₀ * Real.exp (-(r * ∫ τ in t 0..t (Fin.last N), piecewiseAction t u τ * IfF τ)) ∧
        ∫ τ in t 0..t (Fin.last N), piecewiseAction t u τ * IfF τ = ∑ k, u k * I k ∧
        G * (1 - S u (t (Fin.last N))) -
            s * ∫ τ in t 0..t (Fin.last N), piecewiseAction t u τ * ubarF τ =
          G + s * auxCost r (S₀ * G / s) I ubar u) ∧
      ∀ u ∈ actionSet uMin uMax, IsMinOn (fun v => G * (1 - S v (t (Fin.last N))) -
          s * ∫ τ in t 0..t (Fin.last N), piecewiseAction t v τ * ubarF τ)
          (actionSet uMin uMax) u ↔
        IsMinOn (auxCost r (S₀ * G / s) I ubar) (actionSet uMin uMax) u) ∧
    -- (1) bang-bang optimal actions, under the hypotheses that follow
    (∀ b, 0 ≤ b → (0 < b ∨ ∀ k, ubar k ≠ 0) → ∀ u ∈ actionSet uMin uMax,
      IsMinOn (auxCost r b I ubar) (actionSet uMin uMax) u → ∀ k, u k = uMin ∨ u k = uMax) ∧
    -- (2) the reduction to the exposure problem
    (∀ b, (⨅ u ∈ actionSet uMin uMax, (auxCost r b I ubar u : EReal)) =
      ⨅ A, ((-b * Real.exp (-A) : ℝ) : EReal) + exposureValue r uMin uMax I ubar A) ∧
    (∀ b, ∀ u ∈ actionSet uMin uMax, IsMinOn (auxCost r b I ubar) (actionSet uMin uMax) u ↔
      ∃ A, IsMinOn (fun A => ((-b * Real.exp (-A) : ℝ) : EReal) +
          exposureValue r uMin uMax I ubar A) univ A ∧
        ∑ k, u k * I k = A / r ∧
        exposureValue r uMin uMax I ubar A = ((-∑ k, u k * ubar k : ℝ) : EReal)) ∧
    -- (3) the shape of the exposure value function
    (∀ A ∉ Icc (r * uMin * ∑ k, I k) (r * uMax * ∑ k, I k),
      exposureValue r uMin uMax I ubar A = ⊤) ∧
    (∃ φ : ℝ → ℝ,
      (∀ A ∈ Icc (r * uMin * ∑ k, I k) (r * uMax * ∑ k, I k),
        exposureValue r uMin uMax I ubar A = (φ A : EReal)) ∧
      ContinuousOn φ (Icc (r * uMin * ∑ k, I k) (r * uMax * ∑ k, I k)) ∧
      ConvexOn ℝ (Icc (r * uMin * ∑ k, I k) (r * uMax * ∑ k, I k)) φ ∧
      ((∀ k, 0 ≤ ubar k) → AntitoneOn φ (Icc (r * uMin * ∑ k, I k) (r * uMax * ∑ k, I k))) ∧
      ∃ p ≤ N, ∃ a : Fin (p + 1) → ℝ, Monotone a ∧ a 0 = r * uMin * ∑ k, I k ∧
        a (Fin.last p) = r * uMax * ∑ k, I k ∧
        ∀ j : Fin p, ∃ α β : ℝ, ∀ A ∈ Icc (a j.castSucc) (a j.succ), φ A = α * A + β) ∧
    -- (4) the number of optimal actions, under the hypotheses that follow
    (∀ b, 0 ≤ b → (0 < b ∨ ∀ k, ubar k ≠ 0) →
      {u | u ∈ actionSet uMin uMax ∧ IsMinOn (auxCost r b I ubar) (actionSet uMin uMax) u}.encard
        ≤ N + 1) ∧
    -- (5) the threshold structure, under the hypotheses that follow
    (∀ b, 0 ≤ b → (0 < b ∨ ∀ k, ubar k ≠ 0) → ∀ u ∈ actionSet uMin uMax,
      IsMinOn (auxCost r b I ubar) (actionSet uMin uMax) u →
      ∃ lam : ℝ, ∀ k, (ubar k / I k ≤ lam → u k = uMin) ∧ (lam < ubar k / I k → u k = uMax)) ∧
    -- Corollary 1: the best response among the threshold rules
    (∀ b, 0 ≤ b → ∀ lam ∈ insert (0 : ℝ) (Finset.univ.image fun k => ubar k / I k),
      (∀ μ ∈ insert (0 : ℝ) (Finset.univ.image fun k => ubar k / I k),
        auxCost r b I ubar (thresholdAction uMin uMax lam I ubar) ≤
          auxCost r b I ubar (thresholdAction uMin uMax μ I ubar)) →
      thresholdAction uMin uMax lam I ubar ∈ actionSet uMin uMax ∧
        IsMinOn (auxCost r b I ubar) (actionSet uMin uMax)
          (thresholdAction uMin uMax lam I ubar)) ∧
    -- Proposition 2: monotone comparative statics
    (∀ b₁ b₂ (u₁ u₂ : Fin N → ℝ), 0 ≤ b₁ → b₁ < b₂ → u₁ ∈ actionSet uMin uMax →
      u₂ ∈ actionSet uMin uMax → IsMinOn (auxCost r b₁ I ubar) (actionSet uMin uMax) u₁ →
      IsMinOn (auxCost r b₂ I ubar) (actionSet uMin uMax) u₂ →
      r * ∑ k, u₂ k * I k ≤ r * ∑ k, u₁ k * I k ∧ u₂ ≤ u₁) ∧
    (∀ b (u₁ u₂ : Fin N → ℝ), 0 ≤ b → (0 < b ∨ ∀ k, ubar k ≠ 0) → u₁ ∈ actionSet uMin uMax →
      u₂ ∈ actionSet uMin uMax → IsMinOn (auxCost r b I ubar) (actionSet uMin uMax) u₁ →
      IsMinOn (auxCost r b I ubar) (actionSet uMin uMax) u₂ → u₁ ≤ u₂ ∨ u₂ ≤ u₁) := by
  refine ⟨?_, fun b hb hpos u hu' hmin k => bangBang_of_isMinOn hr hI hb hpos hu' hmin k, ?_, ?_,
    fun A hA => exposureValue_eq_top fun v hv hvA => hA (mem_range_of_feasible hr hI hv hvA),
    exposureValue_shape hr hu hI, fun b hb hpos => encard_isMinOn_le hr hI hb hpos,
    fun b hb hpos u hu' hmin => exists_threshold_of_isMinOn hr hI hb hpos hu' hmin, ?_, ?_, ?_⟩
  · -- the reduction of `J_i`
    intro t ubarF IfF G s S₀ S ht hs hIdef hubdef hIfc hIfi hubi hS
    have hcost : ∀ u ∈ actionSet uMin uMax,
        S u (t (Fin.last N)) =
          S₀ * Real.exp (-(r * ∫ τ in t 0..t (Fin.last N), piecewiseAction t u τ * IfF τ)) ∧
        ∫ τ in t 0..t (Fin.last N), piecewiseAction t u τ * IfF τ = ∑ k, u k * I k ∧
        G * (1 - S u (t (Fin.last N))) -
            s * ∫ τ in t 0..t (Fin.last N), piecewiseAction t u τ * ubarF τ =
          G + s * auxCost r (S₀ * G / s) I ubar u := by
      intro u hu'
      obtain ⟨hS0, hSc, hSd⟩ := hS u hu'
      have hlast := susceptible_last ht hSc hIfi hIfc hSd (Fin.last N)
      simp only [Fin.val_last, Fin.is_lt, ite_true] at hlast
      have hIint := integral_piecewiseAction_mul ht u hIfi
      have hI' : ∫ τ in t 0..t (Fin.last N), piecewiseAction t u τ * IfF τ = ∑ k, u k * I k := by
        rw [hIint]; simp only [hIdef]
      have hU' : ∫ τ in t 0..t (Fin.last N), piecewiseAction t u τ * ubarF τ =
          ∑ k, u k * ubar k := by
        rw [integral_piecewiseAction_mul ht u hubi]; simp only [hubdef]
      refine ⟨by rw [hlast, hS0, hIint], hI', ?_⟩
      rw [hlast, hS0, hU', ← hIint, hI', auxCost]
      field_simp
      ring
    refine ⟨hcost, fun u hu' => ?_⟩
    have heq : ∀ v ∈ actionSet uMin uMax, G * (1 - S v (t (Fin.last N))) -
        s * ∫ τ in t 0..t (Fin.last N), piecewiseAction t v τ * ubarF τ =
          G + s * auxCost r (S₀ * G / s) I ubar v := fun v hv => (hcost v hv).2.2
    simp only [isMinOn_iff]
    constructor
    · intro h v hv
      have := h v hv
      rw [heq u hu', heq v hv] at this
      exact le_of_mul_le_mul_left (by linarith) hs
    · intro h v hv
      rw [heq u hu', heq v hv]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (h v hv) hs.le) G
  · -- (2) equal optimal values
    intro b
    apply le_antisymm
    · refine le_iInf fun A => ?_
      rcases composite_cases (b := b) (ubar := ubar) hr hu hI A with ⟨v, hv, -, hg⟩ | hg
      · rw [hg]; exact iInf₂_le v hv
      · rw [hg]; exact le_top
    · exact le_iInf₂ fun u hu' => (iInf_le _ (r * ∑ k, u k * I k)).trans (composite_le hr hu')
  · -- (2) the optimal actions are the inner minimizers at an optimal exposure
    intro b u hu'
    constructor
    · intro hmin
      have hfeas : ∑ k, u k * I k = (r * ∑ k, u k * I k) / r :=
        (mul_div_cancel_left₀ _ hr.ne').symm
      have hinner : ∀ v ∈ actionSet uMin uMax, ∑ k, v k * I k = (r * ∑ k, u k * I k) / r →
          -∑ k, u k * ubar k ≤ -∑ k, v k * ubar k := by
        intro v hv hvA
        have := isMinOn_iff.1 hmin v hv
        simp only [auxCost] at this
        have hrv : r * ∑ k, v k * I k = r * ∑ k, u k * I k := by
          rw [hvA, mul_div_assoc', mul_div_cancel_left₀ _ hr.ne']
        rw [hrv] at this
        linarith
      have hf := exposureValue_eq hu' hfeas hinner
      refine ⟨r * ∑ k, u k * I k, isMinOn_univ_iff.2 fun A' => ?_, hfeas, hf⟩
      rw [hf, ← EReal.coe_add]
      rcases composite_cases (b := b) (ubar := ubar) hr hu hI A' with ⟨v, hv, -, hg⟩ | hg
      · rw [hg]
        refine EReal.coe_le_coe_iff.2 ?_
        have := isMinOn_iff.1 hmin v hv
        simp only [auxCost] at this ⊢
        linarith
      · rw [hg]; exact le_top
    · rintro ⟨A, hA, hsum, hf⟩
      have hrA : r * ∑ k, u k * I k = A := by
        rw [hsum, mul_div_assoc', mul_div_cancel_left₀ _ hr.ne']
      refine isMinOn_iff.2 fun v hv => ?_
      have h1 := composite_le (b := b) (I := I) (ubar := ubar) hr hv
      have h2 : ((-b * Real.exp (-A) : ℝ) : EReal) + exposureValue r uMin uMax I ubar A ≤
          ((-b * Real.exp (-(r * ∑ k, v k * I k)) : ℝ) : EReal) +
            exposureValue r uMin uMax I ubar (r * ∑ k, v k * I k) :=
        isMinOn_univ_iff.1 hA _
      have h3 : ((-b * Real.exp (-A) : ℝ) : EReal) + exposureValue r uMin uMax I ubar A =
          (auxCost r b I ubar u : EReal) := by
        rw [hf, ← EReal.coe_add, auxCost, hrA, sub_eq_add_neg]
      rw [h3] at h2
      exact EReal.coe_le_coe_iff.1 (h2.trans h1)
  · -- Corollary 1
    intro b hb lam _ hmin
    obtain ⟨lam₀, hlam₀, hopt⟩ := exists_candidate_isMinOn (ubar := ubar) hr hu hI hb
    exact ⟨thresholdAction_mem hu lam,
      isMinOn_iff.2 fun v hv => (hmin lam₀ hlam₀).trans (isMinOn_iff.1 hopt v hv)⟩
  · -- Proposition 2 for `b₁ < b₂`
    intro b₁ b₂ u₁ u₂ hb₁ hb₁₂ hu₁ hu₂ hmin₁ hmin₂
    have hE := exposure_antitone hb₁₂ hu₁ hu₂ hmin₁ hmin₂
    refine ⟨hE, ?_⟩
    rcases hb₁.lt_or_eq with hb₁' | hb₁0
    · obtain ⟨l₁, hl₁⟩ := exists_threshold_of_isMinOn hr hI hb₁ (Or.inl hb₁') hu₁ hmin₁
      obtain ⟨l₂, hl₂⟩ := exists_threshold_of_isMinOn hr hI (hb₁.trans hb₁₂.le)
        (Or.inl (hb₁'.trans hb₁₂)) hu₂ hmin₂
      rw [eq_thresholdAction hl₁, eq_thresholdAction hl₂] at hE ⊢
      rcases le_total l₁ l₂ with h | h
      · exact thresholdAction_antitone hu h
      · exact le_of_le_of_exposure_le hr hI (thresholdAction_antitone hu h) hE
    · subst hb₁0
      intro k
      have hk₁ := mem_actionSet.1 hu₁ k
      have hk₂ := mem_actionSet.1 hu₂ k
      rcases lt_or_ge 0 (ubar k) with hū | hū
      · have : u₁ k = uMax := by
          by_contra hne
          exact absurd (isMinOn_iff.1 hmin₁ (Function.update u₁ k uMax)
              ((Set.update_mem_pi_iff_of_mem hu₁).2 fun _ => right_mem_Icc.2 hu))
            (not_le.2 (auxCost_zero_update_uMax_lt (lt_of_le_of_ne hk₁.2 hne) hū))
        rw [this]; exact hk₂.2
      · have : u₂ k = uMin := by
          by_contra hne
          exact absurd (isMinOn_iff.1 hmin₂ (Function.update u₂ k uMin)
              ((Set.update_mem_pi_iff_of_mem hu₂).2 fun _ => left_mem_Icc.2 hu))
            (not_le.2 (auxCost_update_uMin_lt hr hI hb₁₂ (lt_of_le_of_ne hk₂.1 (Ne.symm hne)) hū))
        rw [this]; exact hk₁.1
  · -- Proposition 2 for `b₁ = b₂`
    intro b u₁ u₂ hb hpos hu₁ hu₂ hmin₁ hmin₂
    obtain ⟨l₁, hl₁⟩ := exists_threshold_of_isMinOn hr hI hb hpos hu₁ hmin₁
    obtain ⟨l₂, hl₂⟩ := exists_threshold_of_isMinOn hr hI hb hpos hu₂ hmin₂
    rw [eq_thresholdAction hl₁, eq_thresholdAction hl₂]
    rcases le_total l₁ l₂ with h | h
    · exact Or.inr (thresholdAction_antitone hu h)
    · exact Or.inl (thresholdAction_antitone hu h)

end Domains.Biology.Epidemiology.SocialDistancingBestResponse
