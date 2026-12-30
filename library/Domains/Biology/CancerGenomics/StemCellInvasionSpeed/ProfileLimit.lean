/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StemCellInvasionSpeed.Speed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limits of centered shooting trajectories

Move the origin to the half level. For converging speeds and starting data tending to the
upper equilibrium, the original starting point escapes to the left. A bound on `p` in terms of
the positive part of `u` holds even after a zero. It prevents the limit from crossing zero.
The monotone quantity `d p - c u` gives the end limits without differentiating through a limit.
-/

open Set Filter Topology

namespace Domains.Biology.CancerGenomics.StemCellInvasionSpeed

noncomputable section

variable {P : Law} {c t b R : ℝ} {U : Shot P c}

/-- An entire decreasing trajectory centered at height one half. Its heights lie strictly
between zero and one, tend to one on the left and to zero on the right, and its negative
slope is positive with limit zero on the left. -/
public structure Profile (U : Shot P c) : Prop where
  center : U.u 0 = 1 / 2
  range : ∀ t, U.u t ∈ Ioo (0 : ℝ) 1
  pos : ∀ t, 0 < U.p t
  left : Tendsto U.u atBot (𝓝 1)
  right : Tendsto U.u atTop (𝓝 0)
  flat : Tendsto U.p atBot (𝓝 0)

/-- The profile decreases strictly because `u' = -p < 0`. -/
public theorem Profile.strictAnti (h : Profile U) : StrictAnti U.u := by
  apply strictAnti_of_deriv_neg
  intro t
  rw [(U.du t).deriv]
  exact neg_lt_zero.mpr (h.pos t)

/-- On any bounded centered interval, the heights can be approximated arbitrarily closely
by a shot satisfying `A`. Its half-level position lies to the right of the interval radius. -/
@[expose] public def Approximable (U : Shot P c) (A : ∀ v : ℝ, Shot P v → Prop) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ (v : ℝ) (V : Shot P v) (z : ℝ),
    V.Starts ∧ A v V ∧ R < z ∧ V.u z = 1 / 2 ∧ ∀ x, |x| ≤ R → |V.u (x + z) - U.u x| < ε

private theorem positive_limit_impossible {f g : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt f (g t) t) (hb : ∀ t, f t ≤ b)
    (ht : Tendsto g atTop (𝓝 R)) : R ≤ 0 := by
  by_contra! h
  obtain ⟨a, ha⟩ := eventually_atTop.mp (ht.eventually_const_lt (half_lt_self h))
  exact no_positive_growth (a := a) (half_pos h) hg (fun t _ => hb t) (fun t h => (ha t h).le)

private theorem left_limit_nonpos {f g : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt f (g t) t) (hb : ∀ t, b ≤ f t)
    (ht : Tendsto g atBot (𝓝 R)) : R ≤ 0 := by
  refine positive_limit_impossible (f := fun t => -f (-t)) (g := fun t => g (-t))
    (b := -b) ?_ (fun t => neg_le_neg (hb (-t))) (ht.comp tendsto_neg_atTop_atBot)
  intro t
  simpa [Function.comp_def] using! ((hg (-t)).comp t (hasDerivAt_id' t).neg).neg

private theorem endpoints (h₀ : U.u 0 = 1 / 2) (hc : 0 < c)
    (hu : ∀ t, U.u t ∈ Ioo (0 : ℝ) 1) (hp : ∀ t, 0 < U.p t)
    (hk : ∀ t, U.p t ≤ P.k * U.u t) : Profile U := by
  have anti : Antitone U.u := antitone_of_deriv_nonpos (fun t => (U.du t).differentiableAt)
    fun t => by rw [(U.du t).deriv]; exact neg_nonpos.mpr (hp t).le
  let a := ⨆ t, U.u t
  let b := ⨅ t, U.u t
  have above : BddAbove (range U.u) := ⟨1, by rintro _ ⟨t, rfl⟩; exact (hu t).2.le⟩
  have below : BddBelow (range U.u) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (hu t).1.le⟩
  have ha : Tendsto U.u atBot (𝓝 a) := tendsto_atBot_ciSup anti above
  have hb : Tendsto U.u atTop (𝓝 b) := tendsto_atTop_ciInf anti below
  let F (t : ℝ) := P.d * U.p t - c * U.u t
  have flo (t : ℝ) : -c ≤ F t := by
    unfold F
    linarith [mul_pos P.hd (hp t), mul_lt_mul_of_pos_left (hu t).2 hc]
  have fhi (t : ℝ) : F t ≤ P.d * P.k := by
    unfold F
    exact (sub_le_self _ (mul_pos hc (hu t).1).le).trans (mul_le_mul_of_nonneg_left
      ((hk t).trans (mul_le_of_le_one_right P.hk.le (hu t).2.le)) P.hd.le)
  have fa : P.f a ≤ 0 := left_limit_nonpos U.flux_deriv flo
    (P.lip.continuous.continuousAt.tendsto.comp ha)
  have fb : P.f b ≤ 0 := positive_limit_impossible U.flux_deriv fhi
    (P.lip.continuous.continuousAt.tendsto.comp hb)
  have ea : a = 1 := by
    refine le_antisymm (le_of_tendsto ha (Eventually.of_forall fun t => (hu t).2.le)) ?_
    by_contra! hlt
    have hpos : 0 < a := (hu 0).1.trans_le (le_ciSup above 0)
    exact fa.not_gt (P.pos a ⟨hpos, hlt⟩)
  have eb : b = 0 := by
    refine le_antisymm ?_ (ge_of_tendsto hb (Eventually.of_forall fun t => (hu t).1.le))
    by_contra! hlt
    have hb₁ : b < 1 := (ciInf_le below 0).trans_lt (hu 0).2
    exact fb.not_gt (P.pos b ⟨hlt, hb₁⟩)
  rw [ea] at ha
  rw [eb] at hb
  refine ⟨h₀, hu, hp, ha, hb, ?_⟩
  have mono : Monotone F := monotone_of_deriv_nonneg (fun t => (U.flux_deriv t).differentiableAt)
    fun t => by rw [(U.flux_deriv t).deriv]; exact P.nonneg _
  have hF := tendsto_atBot_ciInf mono (show BddBelow (range F) from
    ⟨-c, by rintro _ ⟨t, rfl⟩; exact flo t⟩)
  let l := ((⨅ t, F t) + c * 1) / P.d
  have hl : Tendsto U.p atBot (𝓝 l) := by
    refine ((hF.add (ha.const_mul c)).div_const P.d).congr' (Eventually.of_forall ?_)
    intro t
    simp only [F, sub_add_cancel, mul_div_cancel_left₀ _ P.hd.ne']
  have hle : l ≤ 0 := left_limit_nonpos (f := fun t => -U.u t) (g := U.p) (b := -1)
    (fun t => by simpa using! (U.du t).neg) (fun t => neg_le_neg (hu t).2.le) hl
  rwa [le_antisymm hle (ge_of_tendsto hl (Eventually.of_forall fun t => (hp t).le))] at hl

private theorem profile_of_bounds (h₀ : U.u 0 = 1 / 2) (hc : 0 < c)
    (hu : ∀ t, U.u t ≤ 1) (hp : ∀ t, 0 ≤ U.p t)
    (hk : ∀ t, U.p t ≤ P.k * max (U.u t) 0) : Profile U := by
  have never (t : ℝ) (hz : U.p t = 0) (hf : P.f (U.u t) = 0) : False := by
    have he := Shot.unique (U := U) (V := Shot.rest P c (U.u t) hf) (t := t) rfl hz
    have e : U.u 0 = U.u t := congrArg Prod.fst (congrFun he 0)
    have hm : U.u t ∈ Ioo (0 : ℝ) 1 := by rw [← e, h₀]; constructor <;> norm_num
    exact (P.pos _ hm).ne' hf
  have pos (t : ℝ) : 0 < U.p t := by
    refine (hp t).lt_of_ne fun he => ?_
    have hm : IsLocalMin U.p t := Eventually.of_forall fun z => he.ge.trans (hp z)
    have h := hm.hasDerivAt_eq_zero (U.dp t)
    rw [← he, mul_zero, sub_zero] at h
    exact never t he.symm ((div_eq_zero_iff.mp h).resolve_right P.hd.ne')
  have range (t : ℝ) : U.u t ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · by_contra! h
      have he := hk t
      rw [max_eq_right h, mul_zero] at he
      exact (pos t).not_ge he
    · refine (hu t).lt_of_ne fun he => ?_
      have hm : IsLocalMax U.u t := Eventually.of_forall fun z => (hu z).trans he.ge
      exact (pos t).ne' (neg_eq_zero.mp (hm.hasDerivAt_eq_zero (U.du t)))
  exact endpoints h₀ hc range pos fun t => by simpa [max_eq_left (range t).1.le] using hk t

private def err (P : Law) (v : ℝ) := 2 * max (P.speed - v) 0 / P.d

private theorem clipped (h : U.Starts) (hc : 3 * P.speed / 4 ≤ c)
    (h₀ : U.p 0 ≤ P.k * U.u 0) (ht : 0 ≤ t) :
    U.p t ≤ P.k * max (U.u t) 0 + err P c := by
  have hd := P.hd
  have ec : 0 ≤ err P c := div_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) hd.le
  have gap : max (P.speed - c) 0 * P.k ≤ (c - P.d * P.k) * err P c := by
    have hm : P.d * P.k ≤ (c - P.d * P.k) * 2 := by
      unfold Law.speed at hc
      linarith
    unfold err
    rw [← mul_div_assoc, le_div_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_right hm (le_max_right (P.speed - c) 0)]
  have hb {z : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ U.u z) :=
    h.barrier (h₀.trans (le_add_of_nonneg_right ec)) gap hz hu
  rcases le_total 0 (U.u t) with hu | hu
  · rw [max_eq_left hu]
    exact hb ht hu
  rw [max_eq_right hu, mul_zero, zero_add]
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' (f := U.u) ht U.continuous.fst.continuousOn
    (show (0 : ℝ) ∈ Icc (U.u t) (U.u 0) from ⟨hu, by linarith [h.1]⟩)
  have ha : AntitoneOn U.p (Icc z t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) U.continuous.snd.continuousOn
      (fun y _ => (U.dp y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy' : z ≤ y := (show y ∈ Icc z t from interior_subset hy).1
    have hy₀ := hz.1.trans hy'
    have hu' : U.u y ≤ 0 := (h.decreasing.antitoneOn hz.1 hy₀ hy').trans he.le
    rw [(U.dp y).deriv, P.left (U.u y) hu']
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (mul_nonneg (by linarith [P.speed_pos]) (h.p_nonneg hy₀))) hd.le
  have hz' := hb hz.1 he.ge
  rw [he, mul_zero, zero_add] at hz'
  exact (ha (left_mem_Icc.mpr hz.2) (right_mem_Icc.mpr hz.2) hz.2).trans hz'

variable {v : ℕ → ℝ} {V : ∀ n, Shot P (v n)} {z : ℕ → ℝ}

private theorem escape (hv : Tendsto v atTop (𝓝 c))
    (hs : Tendsto (fun n => (V n).state 0) atTop (𝓝 (1, 0)))
    (hz : ∀ n, 0 < z n ∧ (V n).u (z n) = 1 / 2) : Tendsto z atTop atTop := by
  let W := Shot.rest P c 1 (P.right 1 le_rfl)
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [Shot.compact_limit V W hv hs R (1 / 4) (by norm_num)] with n hn
  by_contra! h
  have he := hn (z n) (by rw [abs_of_pos (hz n).1]; exact h.le)
  rw [Prod.dist_eq] at he
  have bad : dist ((V n).u (z n)) (1 : ℝ) < 1 / 4 := (max_lt_iff.mp he).1
  rw [(hz n).2, Real.dist_eq] at bad
  norm_num at bad

private theorem limit_profile (hc : P.speed ≤ c) (hv : Tendsto v atTop (𝓝 c))
    (hz : Tendsto z atTop atTop) (hb : ∀ n, (V n).Starts)
    (hs : ∀ n, 3 * P.speed / 4 ≤ v n) (hp : ∀ n, (V n).p 0 ≤ P.k * (V n).u 0)
    (h₀ : U.u 0 = 1 / 2)
    (hi : Tendsto (fun n => ((V n).shift (z n)).state 0) atTop (𝓝 (U.state 0))) :
    Profile U := by
  let W (n : ℕ) := (V n).shift (z n)
  have conv (t : ℝ) : Tendsto (fun n => (W n).state t) atTop (𝓝 (U.state t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Shot.compact_limit W U hv hi |t| ε hε] with n hn using hn t le_rfl
  have cu (t : ℝ) : Tendsto (fun n => (V n).u (t + z n)) atTop (𝓝 (U.u t)) :=
    (continuous_fst.tendsto _).comp (conv t)
  have cp (t : ℝ) : Tendsto (fun n => (V n).p (t + z n)) atTop (𝓝 (U.p t)) :=
    (continuous_snd.tendsto _).comp (conv t)
  have away (t : ℝ) : ∀ᶠ n in atTop, 0 ≤ t + z n := by
    filter_upwards [hz.eventually (eventually_ge_atTop (-t))] with n hn
    linarith
  have herror : Tendsto (fun n => err P (v n)) atTop (𝓝 0) := by
    have hh := (((hv.const_sub P.speed).max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul
      2).div_const P.d
    simpa only [err, max_eq_right (sub_nonpos.mpr hc), mul_zero, zero_div] using! hh
  apply profile_of_bounds h₀ (P.speed_pos.trans_le hc)
  · intro t
    exact le_of_tendsto (cu t) ((away t).mono fun n hn => (hb n).u_le_one hn)
  · intro t
    exact ge_of_tendsto (cp t) ((away t).mono fun n hn => (hb n).p_nonneg hn)
  · intro t
    have hh := (((cu t).max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul P.k).add herror
    rw [add_zero] at hh
    exact le_of_tendsto_of_tendsto (cp t) hh ((away t).mono fun n hn =>
      clipped (hb n) (hs n) (hp n) hn)

private theorem extract (A : ∀ v : ℝ, Shot P v → Prop) (hc : P.speed ≤ c)
    (hv : Tendsto v atTop (𝓝 c)) (hV : ∀ n, (V n).Starts)
    (ha : ∀ n, A (v n) (V n)) (hs : ∀ n, 3 * P.speed / 4 ≤ v n)
    (hp : ∀ n, (V n).p 0 ≤ P.k * (V n).u 0)
    (hi : Tendsto (fun n => (V n).state 0) atTop (𝓝 (1, 0))) :
    ∃ U : Shot P c, Profile U ∧ Approximable U A := by
  have hspeed (n : ℕ) : 0 < v n := by linarith [hs n, P.speed_pos]
  choose z hz he using fun n => (hV n).reaches (hspeed n) (by norm_num) (hV n).1
  have away := escape (V := V) (z := z) hv hi fun n => ⟨hz n, he n⟩
  let B := P.k + P.r / (3 * P.speed / 4)
  have hlow : 0 < 3 * P.speed / 4 := by linarith [P.speed_pos]
  have bounds (n : ℕ) : (V n).p (z n) ∈ Icc 0 B := by
    refine ⟨(hV n).p_nonneg (hz n).le, Shot.p_upper ?_ ?_ (hz n).le⟩
    · exact (hp n).trans ((mul_le_of_le_one_right P.hk.le (hV n).initial_u).trans
        (le_add_of_nonneg_right (div_nonneg P.hr.le hlow.le)))
    · rw [mul_comm, ← div_le_iff₀ (hspeed n)]
      exact (div_le_div_of_nonneg_left P.hr.le hlow (hs n)).trans (le_add_of_nonneg_left P.hk.le)
  obtain ⟨p, _, φ, hm, ht⟩ := isCompact_Icc.tendsto_subseq bounds
  obtain ⟨U, hu, hu'⟩ := Shot.exists_shot P c (1 / 2) p
  let W (n : ℕ) := (V (φ n)).shift (z (φ n))
  have hw : Tendsto (fun n => (W n).state 0) atTop (𝓝 (U.state 0)) := by
    simp only [W, Shot.shift, Shot.state, zero_add, he, hu, hu']
    exact tendsto_const_nhds.prodMk_nhds ht
  have hv' := hv.comp hm.tendsto_atTop
  have hz' := away.comp hm.tendsto_atTop
  refine ⟨U, limit_profile (V := fun n => V (φ n)) (z := z ∘ φ) hc hv' hz'
    (fun n => hV _) (fun n => hs _) (fun n => hp _) hu hw, ?_⟩
  intro R _ ε hε
  obtain ⟨n, hn, hdist⟩ := ((hz'.eventually (eventually_gt_atTop R)).and
    (Shot.compact_limit W U hv' hw R ε hε)).exists
  refine ⟨_, V (φ n), z (φ n), hV _, ha _, hn, he _, ?_⟩
  intro x hx
  have h := hdist x hx
  rw [Prod.dist_eq] at h
  exact (Real.dist_eq _ _).symm.trans_lt (max_lt_iff.mp h).1

private def small (n : ℕ) : ℝ := (1 / ((n : ℝ) + 1)) / 4

private theorem small_pos (n : ℕ) : 0 < small n := by unfold small; positivity

private theorem small_le (n : ℕ) : small n ≤ 1 / 4 := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 4)
  exact div_le_self (by norm_num) (by simp)

private theorem small_limit : Tendsto small atTop (𝓝 0) := by
  unfold small
  simpa only [zero_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 4

/-- At every speed at least the linear speed, a centered profile is approximated by shots
from rest with speeds strictly above that speed. -/
public theorem above_profiles (P : Law) {c : ℝ} (hc : P.speed ≤ c) :
    ∃ U : Shot P c, Profile U ∧ Approximable U (fun v V => c < v ∧ V.p 0 = 0) := by
  let v (n : ℕ) := c + small n
  choose V h₀ hp using fun n => Shot.exists_shot P (v n) (1 - small n) 0
  apply extract (v := v) (V := V) _ hc
  · simpa [v] using small_limit.const_add c
  · intro n
    refine ⟨?_, Or.inl ⟨?_, hp n⟩⟩ <;> rw [h₀] <;> linarith [small_le n, small_pos n]
  · exact fun n => ⟨lt_add_of_pos_right _ (small_pos n), hp n⟩
  · intro n; unfold v; linarith [P.speed_pos, small_pos n]
  · intro n
    rw [hp, h₀]
    exact mul_nonneg P.hk.le (by linarith [small_le n])
  · simp only [Shot.state, h₀, hp]
    exact (by simpa using small_limit.const_sub 1 :
      Tendsto (fun n => 1 - small n) atTop (𝓝 1)).prodMk_nhds tendsto_const_nhds

/-- A centered profile at the linear speed is approximated by shots starting at height one
with positive speeds strictly below the linear speed. -/
public theorem below_profiles (P : Law) :
    ∃ U : Shot P P.speed, Profile U ∧
      Approximable U (fun v V => 0 < v ∧ v < P.speed ∧ V.u 0 = 1) := by
  let v (n : ℕ) := P.speed - P.speed * small n
  choose V h₀ hp using fun n => Shot.exists_shot P (v n) 1 (P.k * small n)
  have low (n : ℕ) : 3 * P.speed / 4 ≤ v n := by
    unfold v
    linarith [mul_le_mul_of_nonneg_left (small_le n) P.speed_pos.le]
  apply extract (v := v) (V := V) _ le_rfl
  · simpa [v] using (small_limit.const_mul P.speed).const_sub P.speed
  · intro n
    exact ⟨by rw [h₀]; norm_num, Or.inr ⟨h₀ n, by rw [hp]; exact mul_pos P.hk (small_pos n)⟩⟩
  · exact fun n => ⟨by linarith [low n, P.speed_pos],
      sub_lt_self _ (mul_pos P.speed_pos (small_pos n)), h₀ n⟩
  · exact low
  · intro n
    rw [hp, h₀]
    exact mul_le_mul_of_nonneg_left (by linarith [small_le n]) P.hk.le
  · simp only [Shot.state, h₀, hp]
    exact tendsto_const_nhds.prodMk_nhds (by simpa using small_limit.const_mul P.k)

end

end Domains.Biology.CancerGenomics.StemCellInvasionSpeed
