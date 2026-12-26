/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.InputToStateStability.Reduction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From smooth transitions to a proper Lyapunov function

Weight the compactly supported transitions so derivatives of each fixed order converge
uniformly on the whole state space. The sum is strictly positive and tends to zero at
infinity. Its reciprocal is smooth even at the origin. A compact minimum over two unit
balls gives the decay rate. Penalizing points inside the state ball avoids any assumption
that the unit sphere is nonempty.
-/

@[expose] public section

noncomputable section

open Set Filter Metric Topology InnerProductSpace WantedExt.Physics
open scoped ContDiff NNReal Pointwise

namespace InputToStateStability

private lemma large_norm_lower {E : Type*} [NormedAddCommGroup E] {V : E → ℝ}
    (h : Tendsto V (cocompact E) atTop) (b : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, R < ‖x‖ → b ≤ V x := by
  obtain ⟨s, hs, hsc⟩ := mem_cocompact.mp (h.eventually (eventually_ge_atTop b))
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun x hx => hsc ?_⟩
  exact fun hxs => hx.not_ge ((mem_closedBall_zero_iff.mp (hR hxs)).trans (le_max_left _ _))

/-- A proper continuous positive-definite function admits an unbounded
radial comparison from below. A one-sided distance penalty gives a
nondecreasing Lipschitz lower bound before strictification. -/
theorem radial_lower {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {V : E → ℝ}
    (hc : Continuous V) (hz : V 0 = 0) (hp : ∀ x, x ≠ 0 → 0 < V x)
    (hproper : Tendsto V (cocompact E) atTop) :
    ∃ a, IsClassKInf a ∧ ∀ x, a ‖x‖ ≤ V x := by
  let F := fun r x => V x + max 0 (r - ‖x‖)
  let B := fun r => sInf (range (F r))
  have hv (x : E) : 0 ≤ V x := by
    by_cases hx : x = 0
    · simp [hx, hz]
    · exact (hp _ hx).le
  have hF (r : ℝ) (x : E) : 0 ≤ F r x := add_nonneg (hv x) (le_max_left _ _)
  have ub (r : ℝ) (x : E) : B r ≤ F r x :=
    csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact hF r y⟩ (mem_range_self _)
  have lb (r b : ℝ) (h : ∀ x, b ≤ F r x) : b ≤ B r :=
    le_csInf (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)
  have hn (r) : 0 ≤ B r := lb _ _ (hF _)
  have hm : Monotone B := by
    intro r s hrs
    exact lb _ _ fun x => (ub _ x).trans
      (add_le_add le_rfl (max_le_max le_rfl (by linarith only [hrs] : r - ‖x‖ ≤ s - ‖x‖)))
  have hdiff (r s : ℝ) (hrs : r ≤ s) : B s - B r ≤ s - r := by
    have h : B s - (s - r) ≤ B r := by
      apply lb
      intro x
      apply sub_le_iff_le_add.mpr
      apply (ub s x).trans
      unfold F
      rw [add_assoc]
      apply add_le_add le_rfl
      exact max_le (add_nonneg (le_max_left _ _) (sub_nonneg.mpr hrs))
        (by linarith only [le_max_right (0 : ℝ) (r - ‖x‖)])
    linarith only [h]
  have hcont : Continuous B := by
    apply LipschitzWith.continuous (K := 1)
    refine LipschitzWith.of_dist_le_mul ?_
    intro r s
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_total r s with hrs | hrs
    · rw [abs_of_nonpos (sub_nonpos.mpr (hm hrs)), abs_of_nonpos (sub_nonpos.mpr hrs)]
      linarith only [hdiff r s hrs]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hm hrs)), abs_of_nonneg (sub_nonneg.mpr hrs)]
      exact hdiff _ _ hrs
  have hpos (r : ℝ) (hr : 0 < r) : 0 < B r := by
    obtain ⟨R, hR, hlarge⟩ := large_norm_lower hproper 1
    have hFc : Continuous (F r) :=
      hc.add (continuous_const.max (continuous_const.sub continuous_norm))
    obtain ⟨y, _, hmin⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
      (nonempty_closedBall.mpr hR) hFc.continuousOn
    have hpy : 0 < F r y := by
      by_cases hy : y = 0
      · simp [F, hy, hz, hr]
      · exact add_pos_of_pos_of_nonneg (hp _ hy) (le_max_left _ _)
    apply lt_of_lt_of_le (lt_min one_pos hpy)
    apply lb
    intro x
    rcases le_or_gt ‖x‖ R with hx | hx
    · exact (min_le_right _ _).trans (hmin (mem_closedBall_zero_iff.mpr hx))
    · exact (min_le_left _ _).trans ((hlarge x hx).trans (le_add_of_nonneg_right (le_max_left _ _)))
  have ht : Tendsto B atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    obtain ⟨R, _, hlarge⟩ := large_norm_lower hproper b
    filter_upwards [eventually_ge_atTop (b + R)] with r hr
    apply lb
    intro x
    rcases le_or_gt ‖x‖ R with hx | hx
    · exact le_add_of_nonneg_of_le (hv x) ((show b ≤ r - ‖x‖ by linarith only [hr, hx]).trans
        (le_max_right _ _))
    · exact (hlarge x hx).trans (le_add_of_nonneg_right (le_max_left _ _))
  let w := fun r : ℝ => r / (1 + r)
  have h1 {r : ℝ} (hr : 0 ≤ r) := add_pos_of_pos_of_nonneg (one_pos : (0 : ℝ) < 1) hr
  refine ⟨fun r => w r * B r, ⟨⟨?_, ?_, by simp [w], ?_⟩, ?_⟩, ?_⟩
  · exact (continuousOn_id.div (continuousOn_const.add continuousOn_id)
      fun _ hr => (h1 hr).ne').mul hcont.continuousOn
  · intro r hr s hs hrs
    have hw : w r < w s := (div_lt_div_iff₀ (h1 hr) (h1 hs)).mpr (by nlinarith only [hrs])
    exact (mul_le_mul_of_nonneg_left (hm hrs.le) (div_nonneg hr (h1 hr).le)).trans_lt
      (mul_lt_mul_of_pos_right hw (hpos s (lt_of_le_of_lt hr hrs)))
  · exact fun r hr => mul_nonneg (div_nonneg hr (h1 hr).le) (hn _)
  · apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually (eventually_ge_atTop (2 * b))]
      with r hr hbr
    have hw : 1 / 2 ≤ w r := (div_le_div_iff₀ zero_lt_two (h1 (zero_le_one.trans hr))).mpr
      (by linarith only [hr])
    exact (show b ≤ 1 / 2 * B r by linarith only [hbr]).trans
      (mul_le_mul_of_nonneg_right hw (hn _))
  · intro x
    apply (mul_le_of_le_one_left (hn _) ((div_le_one (h1 (norm_nonneg _))).mpr
      (le_add_of_nonneg_left zero_le_one))).trans
    simpa [F] using ub ‖x‖ x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)}

private lemma scale_transition {U : E → ℝ} (hc : ContDiff ℝ ∞ U) (hs : HasCompactSupport U)
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i (c • U) x‖ ≤ ε := by
  have hb (i : ℕ) : ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ i U x‖ ≤ M :=
    (hs.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
      (hc.continuous_iteratedFDeriv (mod_cast le_top))
  choose M hM using hb
  let L : ℝ := 1 + ∑ i ∈ Finset.range (k + 2), |M i|
  have hL : 0 < L := by unfold L; positivity
  have hbound {i : ℕ} (hi : i ≤ k + 1) : M i ≤ L := by
    have hmem : i ∈ Finset.range (k + 2) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    exact (le_abs_self _).trans (le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := fun j => |M j|) (fun _ _ => abs_nonneg _) hmem))
  refine ⟨ε / L, div_pos he hL, ?_⟩
  intro i hi x
  rw [iteratedFDeriv_const_smul_apply (hc.contDiffAt.of_le (mod_cast le_top)), norm_smul,
    Real.norm_eq_abs, abs_of_pos (div_pos he hL)]
  exact (mul_le_mul_of_nonneg_left ((hM i x).trans (hbound hi)) (div_pos he hL).le).trans_eq
    (div_mul_cancel₀ _ hL.ne')

/-- Smooth compact transitions all have their maximum at the origin. Each is
nondecreasing along the field. At each nonzero point some transition has
strictly positive derivative. At each point some transition is positive. -/
def HasTransitions (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ U : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
    (∀ k, ContDiff ℝ ∞ (U k)) ∧ (∀ k, HasCompactSupport (U k)) ∧
    (∀ k x, 0 ≤ U k x ∧ U k x ≤ U k 0) ∧ (∀ x, ∃ k, 0 < U k x) ∧
    (∀ k x d, ‖d‖ ≤ 1 → 0 ≤ fderiv ℝ (U k) x (g (x, d))) ∧
    ∀ x, x ≠ 0 → ∃ k, U k x < U k 0 ∧
      ∀ d, ‖d‖ ≤ 1 → 0 < fderiv ℝ (U k) x (g (x, d))

/-- Choose positive coefficients with summable bounds on every derivative.
The resulting positive smooth sum tends to zero at infinity. -/
theorem smooth_transition_sum (h : HasTransitions g) :
    ∃ S : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ S ∧ (∀ x, 0 < S x) ∧ Tendsto S (cocompact _) (𝓝 0) ∧
      ∀ x, x ≠ 0 → S x < S 0 ∧ ∀ d, ‖d‖ ≤ 1 → 0 < fderiv ℝ S x (g (x, d)) := by
  obtain ⟨U, hc, hs, hn, hp, hder, hstrict⟩ := h
  let δ := fun k : ℕ => (1 / 2 : ℝ) ^ k
  have hδ : Summable δ := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hpos (k : ℕ) : 0 < δ k := pow_pos (by norm_num) _
  choose c hcp hbound using fun k => scale_transition (hc k) (hs k) k (hpos k)
  let F := fun k => c k • U k
  have hFc (k : ℕ) : ContDiff ℝ ∞ (F k) := (hc k).const_smul (c k)
  have hFb (k : ℕ) (x) : ‖F k x‖ ≤ δ k := by
    simpa only [F, norm_iteratedFDeriv_zero] using hbound k 0 (Nat.zero_le _) x
  have hFD (k : ℕ) (x) : ‖fderiv ℝ (F k) x‖ ≤ δ k := by
    simpa only [F, norm_iteratedFDeriv_one] using hbound k 1 (Nat.succ_pos k) x
  have hsum (x) : Summable fun k => F k x := .of_norm_bounded hδ fun k => hFb k x
  have hDsum (x) : Summable fun k => fderiv ℝ (F k) x :=
    .of_norm_bounded hδ fun k => hFD k x
  let S := fun x => ∑' k, F k x
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · apply contDiff_tsum_of_eventually hFc (fun _ _ => hδ)
    intro i _
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop i] with k hk x
    exact hbound k i (hk.trans (Nat.le_succ _)) x
  · intro x
    obtain ⟨k, hk⟩ := hp x
    exact (hsum x).tsum_pos (fun i => mul_nonneg (hcp i).le (hn i x).1)
      k (mul_pos (hcp k) hk)
  · have ht (k : ℕ) : Tendsto (F k) (cocompact _) (𝓝 0) := by
      have hcomp : HasCompactSupport (F k) := (hs k).smul_left
      have he := hasCompactSupport_iff_eventuallyEq.mp hcomp
      rw [coclosedCompact_eq_cocompact] at he
      exact tendsto_const_nhds.congr' he.symm
    have hlim := tendsto_tsum_of_dominated_convergence
      (f := fun x k => F k x) (g := fun _ => 0) hδ ht
      (.of_forall fun x k => hFb k x)
    simpa only [tsum_zero] using hlim
  · intro x hx
    obtain ⟨k, hk, hdk⟩ := hstrict x hx
    constructor
    · have hlt : 0 < ∑' i, (F i 0 - F i x) :=
        ((hsum 0).sub (hsum x)).tsum_pos (fun i =>
          sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hn i x).2 (hcp i).le))
          k (sub_pos.mpr (mul_lt_mul_of_pos_left hk (hcp k)))
      rw [(hsum 0).tsum_sub (hsum x)] at hlt
      exact sub_pos.mp hlt
    · intro d hd
      let L := ContinuousLinearMap.apply ℝ ℝ (g (x, d))
      have hdiff (i) : Differentiable ℝ (F i) := (hFc i).differentiable (by simp)
      have hderF (i) :
          L (fderiv ℝ (F i) x) = c i * fderiv ℝ (U i) x (g (x, d)) := by
        unfold F
        rw [fderiv_const_smul ((hc i).differentiable (by simp) _)]
        rfl
      change 0 < L (fderiv ℝ S x)
      unfold S
      rw [fderiv_tsum_apply hδ hdiff hFD (hsum 0) x, L.map_tsum (hDsum x)]
      apply (L.summable (hDsum x)).tsum_pos _ k
      · rw [hderF]
        exact mul_pos (hcp k) (hdk d hd)
      · intro i
        rw [hderF]
        exact mul_nonneg (hcp i).le (hder i x d hd)

/-- Invert the positive sum and subtract its value at zero. -/
theorem proper_energy_of_transitions (h : HasTransitions g) :
    ∃ V : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ V ∧ V 0 = 0 ∧
      Tendsto V (cocompact _) atTop ∧ ∀ x, x ≠ 0 → 0 < V x ∧
      ∀ d, ‖d‖ ≤ 1 → fderiv ℝ V x (g (x, d)) < 0 := by
  obtain ⟨S, hc, hp, ht, hs⟩ := smooth_transition_sum h
  let V := fun x => (S x)⁻¹ - (S 0)⁻¹
  have hV : ContDiff ℝ ∞ V := (hc.inv fun _ => (hp _).ne').sub contDiff_const
  refine ⟨V, hV, sub_self _, ?_, ?_⟩
  · have hlim : Tendsto S (cocompact _) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, .of_forall hp⟩
    have hi : Tendsto (fun x => (S x)⁻¹) (cocompact _) atTop :=
      tendsto_inv_nhdsGT_zero.comp hlim
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [hi.eventually (eventually_ge_atTop (b + (S 0)⁻¹))] with x hx
    exact le_sub_iff_add_le.mpr hx
  · intro x hx
    obtain ⟨hlt, hder⟩ := hs x hx
    refine ⟨sub_pos.mpr (by simpa only [one_div] using
      (one_div_lt_one_div_of_lt (hp x) hlt)), ?_⟩
    intro d hd
    unfold V
    rw [fderiv_sub_const]
    have hv := (hasDerivAt_inv (hp x).ne').comp_hasFDerivAt x
      ((hc.differentiable (by simp) x).hasFDerivAt)
    change fderiv ℝ ((fun y : ℝ => y⁻¹) ∘ S) x (g (x, d)) < 0
    rw [hv.fderiv, smul_apply, smul_eq_mul]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr (pow_pos (hp x) _))) (hder d hd)

private lemma decay_rate (hg : Continuous g) (h0 : ∀ d, ‖d‖ ≤ 1 → g (0, d) = 0)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hc : ContDiff ℝ ∞ V)
    (hd : ∀ x, x ≠ 0 → ∀ d, ‖d‖ ≤ 1 → fderiv ℝ V x (g (x, d)) < 0) :
    ∃ q : ℝ → ℝ, ContinuousOn q (Ici 0) ∧ q 0 = 0 ∧ (∀ r > 0, 0 < q r) ∧
      ∀ x, x ≠ 0 → ∀ d, ‖d‖ ≤ 1 → ⟪gradient V x, g (x, d)⟫_ℝ ≤ -q ‖x‖ := by
  let K := (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ×ˢ
    (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hne : K.Nonempty :=
    ⟨(0, 0), mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩
  let F := fun (r : ℝ) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) =>
    -fderiv ℝ V (r • p.1) (g (r • p.1, p.2)) + r * (1 - ‖p.1‖)
  have hF : Continuous (Function.uncurry F) := by
    have hgrad := hc.continuous_fderiv_apply (by simp)
    exact (hgrad.comp ((continuous_fst.smul continuous_snd.fst).prodMk
      (hg.comp ((continuous_fst.smul continuous_snd.fst).prodMk continuous_snd.snd)))).neg.add
      (continuous_fst.mul (continuous_const.sub continuous_snd.fst.norm))
  let q := fun r => sInf (F r '' K)
  have hmin (r) : ∃ p ∈ K, q r = F r p ∧ ∀ z ∈ K, F r p ≤ F r z :=
    hK.exists_sInf_image_eq_and_le hne (hF.comp (.prodMk_right r)).continuousOn
  refine ⟨q, (hK.continuous_sInf hF).continuousOn, ?_, ?_, ?_⟩
  · obtain ⟨p, hp, he, _⟩ := hmin 0
    rw [he]
    simp [F, h0 _ (mem_closedBall_zero_iff.mp hp.2)]
  · intro r hr
    obtain ⟨p, hp, he, _⟩ := hmin r
    rw [he]
    have hu := mem_closedBall_zero_iff.mp hp.1
    have hv := mem_closedBall_zero_iff.mp hp.2
    by_cases hu0 : p.1 = 0
    · simpa [F, hu0, h0 _ hv] using hr
    · exact add_pos_of_pos_of_nonneg
        (neg_pos.mpr (hd _ (smul_ne_zero hr.ne' hu0) _ hv))
        (mul_nonneg hr.le (sub_nonneg.mpr hu))
  · intro x hx d hdn
    obtain ⟨p, _, he, hle⟩ := hmin ‖x‖
    let u := ‖x‖⁻¹ • x
    have hn := norm_pos_iff.mpr hx
    have hu : ‖u‖ = 1 := by
      unfold u
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    have hsm : ‖x‖ • u = x := smul_inv_smul₀ hn.ne' _
    have h := hle (u, d)
      ⟨mem_closedBall_zero_iff.mpr hu.le, mem_closedBall_zero_iff.mpr hdn⟩
    change F ‖x‖ p ≤ -fderiv ℝ V (‖x‖ • u) (g (‖x‖ • u, d)) + ‖x‖ * (1 - ‖u‖) at h
    rw [hsm, hu, sub_self, mul_zero, add_zero] at h
    rw [inner_gradient_left, he]
    exact le_neg.mpr h

/-- Obtain radial bounds and a single decay rate for all inputs. -/
theorem robust_lyapunov_of_transitions (hg : Continuous g)
    (h0 : ∀ d, ‖d‖ ≤ 1 → g (0, d) = 0) (h : HasTransitions g) : RobustLyapunov g := by
  obtain ⟨V, hc, hz, ht, hs⟩ := proper_energy_of_transitions h
  obtain ⟨a, ha, hlow⟩ := radial_lower hc.continuous hz (fun x hx => (hs x hx).1) ht
  obtain ⟨b, hb, hupp⟩ := radial_majorant V hc.continuous hz
  obtain ⟨q, hq, hq0, hp, hdec⟩ := decay_rate hg h0 hc (fun x hx => (hs x hx).2)
  exact ⟨V, a, b, q, hc, ha, hb, hq, hq0, hp, fun x => ⟨hlow x, hupp x⟩, hdec⟩

end InputToStateStability
