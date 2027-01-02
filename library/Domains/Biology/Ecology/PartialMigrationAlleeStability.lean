/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.PartialMigrationAllee
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Slow evolution of partial migration under a migrant Allee effect

At fixed migrant fraction the egg count two generations later is a scalar function of
current eggs. Its contraction near the positive equilibrium controls how closely both
generations follow the moving equilibrium. The selection gradient on this branch points
towards the ideal free fraction even if the resident fertility has zero derivative there.
-/

noncomputable section

open Set Function Filter Topology MathlibExt.Dynamics.FixedPointStability

namespace Domains.Biology.Ecology.PartialMigrationAllee.Model

variable (M : Model)

private abbrev State := Fin 3 → ℝ

private def eggs (x : State) : ℝ := M.fM (M.zM x) * x 1 + M.fN (M.zN x) * x 2

private def stages (u b : ℝ) : State := ![b, u * M.sM * b, (1 - u) * M.sN * b]

private lemma eggs_next (u : ℝ) (x : State) :
    M.eggs (M.ecoMap u x) = x 0 * M.Q u (x 0) := by
  simp [eggs, zM, zN, ecoMap, Q, d₁, d₂]
  ring_nf

-- The two egg errors trade places after one step; only one of them contracts.
private def tracking (B : ℝ → ℝ) (k l : ℝ) (x : State) (u : ℝ) : ℝ :=
  dist x (M.stages u (B u)) + k * dist (x 0) (B u) + l * dist (M.eggs x) (B u)

private lemma staged_dist (u b : ℝ) (x : State) (hu : u ∈ Icc (0 : ℝ) 1)
    (hsM : M.sM ∈ Icc (0 : ℝ) 1) (hsN : M.sN ∈ Icc (0 : ℝ) 1) :
    dist (M.ecoMap u x) (M.stages u b) ≤ dist (x 0) b + dist (M.eggs x) b := by
  have h (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
      dist (c * x 0) (c * b) ≤ dist (x 0) b + dist (M.eggs x) b := by
    apply le_add_of_le_of_nonneg _ dist_nonneg
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hc.1, Real.dist_eq]
    exact mul_le_of_le_one_left (abs_nonneg _) hc.2
  rw [dist_pi_le_iff']
  intro i
  fin_cases i
  · exact le_add_of_nonneg_left dist_nonneg
  · exact h (u * M.sM) ⟨mul_nonneg hu.1 hsM.1, (mul_le_of_le_one_left hsM.1 hu.2).trans hsM.2⟩
  · exact h ((1 - u) * M.sN) ⟨mul_nonneg (sub_nonneg.mpr hu.2) hsN.1,
      (mul_le_of_le_one_left hsN.1 (sub_le_self _ hu.1)).trans hsN.2⟩

private lemma tracking_step {C A N K : ℝ} (h : M.Assumptions C A N K)
    (B : ℝ → ℝ) (x : State) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
    {r k l : ℝ} (hl : 0 ≤ l) (hk : 1 + l * r = k) (hkl : 1 + k = l)
    (hr : dist (x 0 * M.Q u (x 0)) (B u) ≤ r * dist (x 0) (B u)) :
    M.tracking B k l (M.ecoMap u x) u + dist x (M.stages u (B u)) ≤
      M.tracking B k l x u := by
  have hd := M.staged_dist u (B u) x hu ⟨h.sM_nonneg, h.sM_le_one⟩ ⟨h.sN_nonneg, h.sN_le_one⟩
  unfold tracking
  rw [eggs_next, show M.ecoMap u x 0 = M.eggs x from rfl]
  linear_combination hd + l * hr + hk * dist (x 0) (B u) + hkl * dist (M.eggs x) (B u)

private def branch (B : ℝ → ℝ) (u : ℝ) : State := M.stages u (B u)

private lemma tracking_shift (B : ℝ → ℝ) (x : State) {u v k l P : ℝ}
    (hk : 0 ≤ k) (hl : 0 ≤ l)
    (h : dist (M.branch B u) (M.branch B v) ≤ P * dist u v) :
    M.tracking B k l x v ≤ M.tracking B k l x u + (1 + k + l) * P * dist u v := by
  have hb : dist (B u) (B v) ≤ P * dist u v :=
    (dist_le_pi_dist (M.branch B u) (M.branch B v) 0).trans h
  have h₁ := (dist_triangle x (M.branch B u) (M.branch B v)).trans (add_le_add_right h _)
  have h₂ := (dist_triangle (x 0) (B u) (B v)).trans (add_le_add_right hb _)
  have h₃ := (dist_triangle (M.eggs x) (B u) (B v)).trans (add_le_add_right hb _)
  unfold tracking
  unfold branch at h₁
  linear_combination h₁ + k * h₂ + l * h₃

private def selection (y : State × ℝ) : ℝ :=
  (M.sM * M.fM (M.zM y.1) - M.sN * M.fN (M.zN y.1)) / (2 * M.netReproductiveNumber y.1 y.2)

private lemma darwinian_eq (t : ℝ) (y : State × ℝ) :
    M.darwinianMap t y = (M.ecoMap y.2 y.1, y.2 + t * M.selection y) := by
  have hd := (((hasDerivAt_id' y.2).mul_const M.sM).mul_const (M.fM (M.zM y.1))).add
    (((hasDerivAt_id' y.2).const_sub 1).mul_const M.sN |>.mul_const (M.fN (M.zN y.1)))
  have he : deriv (fun v => M.netReproductiveNumber y.1 v) y.2 =
      M.sM * M.fM (M.zM y.1) - M.sN * M.fN (M.zN y.1) := by
    exact hd.deriv.trans (by ring)
  rw [darwinianMap, he, selection]
  congr 2
  ring

private def energy (B : ℝ → ℝ) (k l W a : ℝ) (y : State × ℝ) : ℝ :=
  M.tracking B k l y.1 y.2 + (1 + W) * dist y.2 a

-- Moving the fraction by the on-branch gradient decreases its distance to a by exactly
-- t|g|. The perturbation of the gradient off the branch is at most Ld.
private lemma trait_step {a u g f t L d : ℝ} (ht : 0 < t) (h : dist f g ≤ L * d)
    (hs : (u < a → 0 < g) ∧ (u = a → g = 0) ∧ (a < u → g < 0))
    (hn : t * |g| ≤ dist u a) :
    dist (u + t * f) a ≤ dist u a - t * |g| + t * (L * d) ∧
    dist u (u + t * f) ≤ t * |g| + t * (L * d) := by
  have he : dist (u + t * g) a = dist u a - t * |g| := by
    rw [Real.dist_eq] at hn
    rw [Real.dist_eq, Real.dist_eq]
    rcases lt_trichotomy u a with hu | hu | hu
    · rw [abs_of_neg (sub_neg.mpr hu)] at hn ⊢
      rw [abs_of_pos (hs.1 hu)] at hn ⊢
      rw [abs_of_nonpos (by linarith : u + t * g - a ≤ 0)]
      ring
    · simp [hu, hs.2.1 hu]
    · rw [abs_of_pos (sub_pos.mpr hu)] at hn ⊢
      rw [abs_of_neg (hs.2.2 hu)] at hn ⊢
      rw [abs_of_nonneg (by linarith : 0 ≤ u + t * g - a)]
      ring
  have he' : dist u (u + t * g) = t * |g| := by
    rw [dist_comm, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos ht]
  have hf : dist (u + t * g) (u + t * f) ≤ t * (L * d) := by
    rw [dist_comm, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos ht]
    rw [Real.dist_eq] at h
    exact mul_le_mul_of_nonneg_left h ht.le
  constructor
  · rw [← he, dist_comm _ a, dist_comm (u + t * g) a]
    exact (dist_triangle _ _ _).trans (add_le_add_right hf _)
  · rw [← he']
    exact (dist_triangle _ _ _).trans (add_le_add_right hf _)

private lemma energy_drop {E E' d w v z t L W : ℝ} (hw : 0 ≤ W)
    (hd : 0 ≤ d) (hz : 0 ≤ z) (ht : 0 < t) (hsmall : (1 + 2 * W) * L * t < 1)
    (hE : E' + d ≤ E + W * (t * z + t * (L * d)))
    (hv : v ≤ w - t * z + t * (L * d)) (hne : d = 0 → 0 < z) :
    E' + (1 + W) * v < E + (1 + W) * w := by
  have hpos : 0 < (1 - (1 + 2 * W) * L * t) * d + t * z := by
    rcases hd.eq_or_lt with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hsmall.le) hd)
        (mul_pos ht (hne h.symm))
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hsmall) h) (mul_nonneg ht.le hz)
  linear_combination hE + (1 + W) * hv + hpos

-- A strict local Lyapunov function need not give a geometric rate of attraction.
private lemma stable_of_decay {Y : Type*} [MetricSpace Y] [ProperSpace Y] {F : Y → Y}
    {V : Y → ℝ} {p : Y} (S : Set Y) (hp : F p = p) (hz : V p = 0)
    (hc : ∀ᶠ y in 𝓝 p, ContinuousAt F y ∧ ContinuousAt V y)
    (hb : ∀ᶠ y in 𝓝 p, dist y p ≤ V y)
    (hd : ∀ᶠ y in 𝓝 p, y ≠ p → V (F y) < V y) :
    IsLocallyAsymptoticallyStableOn F S p := by
  have hf := hc.self_of_nhds.1.tendsto
  rw [hp] at hf
  have hloc : ∀ᶠ y in 𝓝 p, dist y p ≤ V y ∧ dist (F y) p ≤ V (F y) ∧
      ContinuousAt V y ∧ ContinuousAt (V ∘ F) y ∧ V (F y) ≤ V y ∧
      (y ≠ p → V (F y) < V y) := by
    filter_upwards [hc, hb, hd, hf.eventually hb, hf.eventually hc] with y hy hyb hyd hfb hfc
    refine ⟨hyb, hfb, hy.2, hfc.2.comp hy.1, ?_, hyd⟩
    by_cases he : y = p
    · simp [he, hp]
    · exact (hyd he).le
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hloc
  have trap (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ y, dist y p < δ →
      ∀ n : ℕ, F^[n] y ∈ Metric.closedBall p r ∧ V (F^[n] y) < min r ε := by
    have hs : ∀ᶠ y in 𝓝 p, y ∈ Metric.closedBall p r ∧ V y < min r ε :=
      (eventually_mem_set.mpr (Metric.closedBall_mem_nhds p hr)).and
        (hc.self_of_nhds.2.eventually (gt_mem_nhds (hz ▸ lt_min hr hε : V p < min r ε)))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hs
    refine ⟨δ, hδ, fun y hy n => ?_⟩
    induction n with
    | zero => exact h hy
    | succ n ih =>
      rw [iterate_succ_apply']
      obtain ⟨-, h₁, -, -, h₂, -⟩ := hball ih.1
      exact ⟨Metric.mem_closedBall.mpr (h₁.trans (h₂.trans
        (ih.2.le.trans (min_le_left _ _)))), h₂.trans_lt ih.2⟩
  constructor
  · intro ε hε
    obtain ⟨δ, hδ, hs⟩ := trap ε hε
    refine ⟨δ, hδ, fun y _ hy n => ?_⟩
    obtain ⟨h₁, h₂⟩ := hs y hy n
    exact (hball h₁).1.trans_lt (h₂.trans_le (min_le_right _ _))
  · obtain ⟨δ, hδ, hs⟩ := trap r hr
    refine ⟨δ, hδ, fun y _ hy => ?_⟩
    let z (n : ℕ) := F^[n] y
    have hz' (n : ℕ) : z n ∈ Metric.closedBall p r := (hs y hy n).1
    have hm : Antitone (fun n => V (z n)) := by
      refine antitone_nat_of_succ_le fun n => ?_
      simpa only [z, iterate_succ_apply'] using (hball (hz' n)).2.2.2.2.1
    have hlim := tendsto_atTop_ciInf hm
      ⟨0, forall_mem_range.mpr fun n => dist_nonneg.trans (hball (hz' n)).1⟩
    obtain ⟨a, ha, φ, hφ, hsub⟩ := (isCompact_closedBall p r).tendsto_subseq hz'
    obtain ⟨-, -, h₁, h₂, -, h₃⟩ := hball ha
    have e₁ := tendsto_nhds_unique (hlim.comp hφ.tendsto_atTop) (h₁.tendsto.comp hsub)
    have hnext : Tendsto (fun n => V (F (z n))) atTop (𝓝 (⨅ n, V (z n))) := by
      simpa only [comp_def, z, iterate_succ_apply'] using hlim.comp (tendsto_add_atTop_nat 1)
    have e₂ := tendsto_nhds_unique (hnext.comp hφ.tendsto_atTop) (h₂.tendsto.comp hsub)
    have hap : a = p := by
      by_contra hne
      exact (h₃ hne).ne (e₂.symm.trans e₁)
    rw [hap, hz] at e₁
    rw [e₁] at hlim
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (hball (hz' n)).1) hlim)

-- Compare two eggs at the same fraction. The fraction component cancels in the
-- strict derivative estimate, so no bound on the other partial derivative is needed.
private lemma vertical_bound {H : ℝ × ℝ → ℝ} {a b d : ℝ}
    (hc : ContDiffAt ℝ 1 H (a, b)) (hd : HasDerivAt (fun x => H (a, x)) d b)
    (hd₁ : |d| < 1) : ∃ r ∈ Ioo (0 : ℝ) 1, ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((a, b), (a, b)),
      z.1.1 = z.2.1 → dist (H z.1) (H z.2) ≤ r * dist z.1.2 z.2.2 := by
  obtain ⟨r, hr, hr'⟩ := exists_between hd₁
  refine ⟨r, ⟨(abs_nonneg _).trans_lt hr, hr'⟩, ?_⟩
  have hs := hc.hasStrictFDerivAt_fderiv one_ne_zero
  have he : fderiv ℝ H (a, b) (0, 1) = d :=
    (hs.hasFDerivAt.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk
      (hasDerivAt_id' b))).unique hd
  filter_upwards [hs.isLittleO.def (sub_pos.mpr hr)] with z hz h
  obtain ⟨⟨u, x⟩, v, y⟩ := z
  change u = v at h
  subst v
  have he' : ((u, x) - (u, y) : ℝ × ℝ) = (x - y) • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  change ‖H (u, x) - H (u, y) - fderiv ℝ H (a, b) ((u, x) - (u, y))‖ ≤
    (r - |d|) * ‖(u, x) - (u, y)‖ at hz
  rw [← dist_eq_norm (u, x) (u, y), dist_prod_same_left, he', map_smul, smul_eq_mul,
    Real.norm_eq_abs, he, Real.dist_eq] at hz
  change dist (H (u, x)) (H (u, y)) ≤ r * dist x y
  rw [Real.dist_eq, Real.dist_eq]
  have ht := abs_sub_le (H (u, x) - H (u, y)) ((x - y) * d) 0
  rw [sub_zero, sub_zero, abs_mul] at ht
  linarith

private lemma root_and_bound {Q : ℝ → ℝ → ℝ} {a b d : ℝ}
    (hc : ContDiffAt ℝ 1 (uncurry Q) (a, b)) (hd : HasDerivAt (Q a) d b)
    (hd₀ : d < 0) (hd₁ : 0 ≤ 1 + b * d) (hb : 0 < b) (hq : Q a b = 1) :
    ∃ B : ℝ → ℝ, B a = b ∧ ContDiffAt ℝ 1 B a ∧ (∀ᶠ u in 𝓝 a, Q u (B u) = 1) ∧
      ∃ r ∈ Ioo (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (a, b),
        dist (z.2 * Q z.1 z.2) (B z.1) ≤ r * dist z.2 (B z.1) := by
  have he : fderiv ℝ (uncurry Q) (a, b) (0, 1) = d :=
    ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt b
      ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b))).unique hd
  have hi : (fderiv ℝ (uncurry Q) (a, b) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · refine ContinuousLinearMap.ext_ring ?_
      simp [he, hd₀.ne]
    · refine ContinuousLinearMap.ext_ring ?_
      simp [he, hd₀.ne]
  let B := hc.implicitFunction one_ne_zero hi
  have heq : B a = b := hc.implicitFunction_apply_self one_ne_zero hi
  have hB : ContDiffAt ℝ 1 B a := hc.contDiffAt_implicitFunction one_ne_zero hi
  have hroot : ∀ᶠ u in 𝓝 a, Q u (B u) = 1 :=
    (hc.eventually_apply_implicitFunction one_ne_zero hi).mono fun _ h => h.trans hq
  refine ⟨B, heq, hB, hroot, ?_⟩
  let H : ℝ × ℝ → ℝ := fun z => z.2 * Q z.1 z.2
  have hH : ContDiffAt ℝ 1 H (a, b) := contDiffAt_snd.mul hc
  have hH' : HasDerivAt (fun x => H (a, x)) (1 + b * d) b := by
    have ht : HasDerivAt (fun x => H (a, x)) (1 * Q a b + b * d) b :=
      (hasDerivAt_id' b).mul hd
    rwa [hq, mul_one] at ht
  have hlt : |1 + b * d| < 1 := by
    rw [abs_of_nonneg hd₁]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hb hd₀)
  obtain ⟨r, hr, h⟩ := vertical_bound hH hH' hlt
  refine ⟨r, hr, ?_⟩
  have ht : Tendsto (fun z : ℝ × ℝ => (z, (z.1, B z.1))) (𝓝 (a, b)) (𝓝 ((a, b), (a, b))) := by
    have hh : Tendsto B (𝓝 a) (𝓝 b) := heq ▸ hB.continuousAt.tendsto
    exact tendsto_id.prodMk_nhds (continuousAt_fst.tendsto.prodMk_nhds
      (hh.comp continuousAt_fst.tendsto))
  filter_upwards [ht.eventually h, (continuousAt_fst (p := (a, b))).eventually hroot]
    with z hz hq'
  simpa only [H, hq', mul_one] using hz rfl

private lemma stages_values (u b : ℝ) :
    M.zM (M.stages u b) = M.d₁ u * b ∧ M.zN (M.stages u b) = M.d₂ u * b ∧
    M.netReproductiveNumber (M.stages u b) u = M.Q u b := by
  have hm : M.zM (M.stages u b) = M.d₁ u * b := by simp [zM, stages, d₁]; ring
  have hn : M.zN (M.stages u b) = M.d₂ u * b := by simp [zN, stages, d₂]; ring
  exact ⟨hm, hn, by rw [netReproductiveNumber, hm, hn, Q]⟩

variable {M} {C A N K a b : ℝ}

-- The derivative of b f(d b) is nonnegative by monotonicity of z f(z),
-- without requiring f' itself to be strictly negative.
private lemma scaled_slope {f : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hf : DifferentiableAt ℝ f (d * b)) (hm : MonotoneOn (fun z => z * f z) (Ici 0)) :
    HasDerivAt (fun z => f (d * z)) (deriv f (d * b) * d) b ∧
    0 ≤ f (d * b) + b * (deriv f (d * b) * d) := by
  have he : HasDerivAt (fun z => d * z) d b := by simpa using (hasDerivAt_id' b).const_mul d
  refine ⟨hf.hasDerivAt.comp b he, ?_⟩
  have h := hm.derivWithin_nonneg (x := d * b)
  have hp : HasDerivAt (fun z => z * f z) (1 * f (d * b) + d * b * deriv f (d * b)) (d * b) :=
    (hasDerivAt_id' _).mul hf.hasDerivAt
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds (mul_pos hd hb)), hp.deriv] at h
  linarith

private lemma local_branch (h : M.Assumptions C A N K) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : 0 < b) (hm : M.d₁ a * b = K) (hn : M.d₂ a * b = N)
    (hf : ContDiffAt ℝ 1 M.fM K) (hg : ContDiffAt ℝ 1 M.fN N) :
    ∃ B : ℝ → ℝ, B a = b ∧ ContDiffAt ℝ 1 B a ∧ (∀ᶠ u in 𝓝 a, M.Q u (B u) = 1) ∧
      ∃ r ∈ Ioo (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (a, b),
        dist (z.2 * M.Q z.1 z.2) (B z.1) ≤ r * dist z.2 (B z.1) := by
  have hM := h.C₀_pos.trans h.C₀_lt_KM
  have hN : 0 < N := pos_of_mul_pos_right (h.C₀_pos.trans h.C₀_lt_p_mul_KN) h.p_pos.le
  have hs : 0 < M.sM := h.sM_nonneg.lt_of_ne (fun he => by
    have h' := h.sM_mul_fM_KM
    rw [← he, zero_mul] at h'
    exact zero_ne_one h')
  have hd₁ := pos_of_mul_pos_left (hm.symm ▸ hM : 0 < M.d₁ a * b) hb.le
  have hd₂ := pos_of_mul_pos_left (hn.symm ▸ hN : 0 < M.d₂ a * b) hb.le
  rw [← hm] at hf
  rw [← hn] at hg
  have hf' := hf.comp (f := fun z : ℝ × ℝ => M.d₁ z.1 * z.2) (a, b) (by unfold d₁; fun_prop)
  have hg' := hg.comp (f := fun z : ℝ × ℝ => M.d₂ z.1 * z.2) (a, b) (by unfold d₂; fun_prop)
  have hc : ContDiffAt ℝ 1 (uncurry M.Q) (a, b) :=
    ((contDiffAt_fst.mul contDiffAt_const).mul hf').add
      (((contDiffAt_const.sub contDiffAt_fst).mul contDiffAt_const).mul hg')
  have hq : M.Q a b = 1 := by
    rw [Q, hm, hn, mul_assoc, h.sM_mul_fM_KM, mul_assoc (1 - a), h.sN_mul_fN_KN]
    ring
  obtain ⟨dM, h₁⟩ := scaled_slope hd₁ hb (hf.differentiableAt one_ne_zero) h.monotoneOn_mul_fM
  obtain ⟨dN, h₂⟩ := scaled_slope hd₂ hb (hg.differentiableAt one_ne_zero) h.monotoneOn_mul_fN
  have hα := mul_pos ha.1 hs
  have hβ := mul_nonneg (sub_nonneg.mpr ha.2.le) h.sN_nonneg
  have hfa := h.fM_strictAntiOn.antitoneOn.derivWithin_nonpos (x := K)
  have hga := h.fN_strictAntiOn.antitoneOn.derivWithin_nonpos (x := N)
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds h.C₀_lt_KM)] at hfa
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hN)] at hga
  have hlt := lt_of_le_of_ne hfa (h.deriv_fM_ne_zero K hM h.C₀_lt_KM.ne')
  refine root_and_bound hc ((dM.const_mul (a * M.sM)).add (dN.const_mul ((1 - a) * M.sN)))
    ?_ ?_ hb hq
  · rw [hm, hn]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hα (mul_neg_of_neg_of_pos hlt hd₁))
      (mul_nonpos_of_nonneg_of_nonpos hβ (mul_nonpos_of_nonpos_of_nonneg hga hd₂.le))
  · unfold Q at hq
    linear_combination (a * M.sM) * h₁ + ((1 - a) * M.sN) * h₂ + hq

private lemma gap_sign {u m n : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hq : u * m + (1 - u) * n = 1) :
    (1 < m ∨ n < 1 → 0 < m - n) ∧ (m < 1 ∨ 1 < n → m - n < 0) := by
  have h₁ : (1 - u) * (m - n) = m - 1 := by linarith
  have h₂ : u * (m - n) = 1 - n := by linarith
  constructor
  · rintro (h | h)
    · exact pos_of_mul_pos_right (h₁.symm ▸ sub_pos.mpr h) (sub_nonneg.mpr hu.2.le)
    · exact pos_of_mul_pos_right (h₂.symm ▸ sub_pos.mpr h) hu.1.le
  · rintro (h | h)
    · exact neg_of_mul_neg_right (h₁.symm ▸ sub_neg.mpr h) (sub_nonneg.mpr hu.2.le)
    · exact neg_of_mul_neg_right (h₂.symm ▸ sub_neg.mpr h) hu.1.le

-- On the branch Q = 1, the two normalized payoffs average to one. Comparing eggs to
-- the reference count tells us which of the two payoffs is strictly on the desired side.
private lemma inward (h : M.Assumptions C A N K) (hp : M.p * M.sN < M.sM)
    (hq : M.q * M.sM < M.sN) (hb : 0 < b) (hm : M.d₁ a * b = K) (hn : M.d₂ a * b = N)
    (B : ℝ → ℝ) (hB : B a = b) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hz : C < M.d₁ u * B u) (hw : 0 < M.d₂ u * B u) (hr : M.Q u (B u) = 1) :
    let g := M.selection (M.branch B u, u)
    (u < a → 0 < g) ∧ (u = a → g = 0) ∧ (a < u → g < 0) := by
  have hsM := (mul_nonneg h.p_pos.le h.sN_nonneg).trans_lt hp
  have hsN := (mul_nonneg h.q_pos.le h.sM_nonneg).trans_lt hq
  have hN := pos_of_mul_pos_right (h.C₀_pos.trans h.C₀_lt_p_mul_KN) h.p_pos.le
  have hd : 0 < M.d₁ u := by
    unfold d₁
    exact add_pos (mul_pos hu.1 hsM) (mul_pos (mul_pos h.p_pos (sub_pos.mpr hu.2)) hsN)
  have he : 0 < M.d₂ u := by
    unfold d₂
    exact add_pos (mul_pos (mul_pos h.q_pos hu.1) hsM) (mul_pos (sub_pos.mpr hu.2) hsN)
  have dm : StrictMono M.d₁ := by
    intro v w hv
    unfold d₁
    linarith [mul_pos (sub_pos.mpr hv) (sub_pos.mpr hp)]
  have dn : StrictAnti M.d₂ := by
    intro v w hv
    unfold d₂
    linarith [mul_pos (sub_pos.mpr hv) (sub_pos.mpr hq)]
  have hgap := gap_sign (m := M.sM * M.fM (M.d₁ u * B u))
    (n := M.sN * M.fN (M.d₂ u * B u)) hu (by unfold Q at hr; linarith)
  obtain ⟨hzM, hzN, hR⟩ := M.stages_values u (B u)
  dsimp only [selection, branch]
  rw [hR, hr, hzM, hzN]
  refine ⟨fun h₀ => div_pos (hgap.1 ?_) (by norm_num), ?_,
    fun h₀ => div_neg_of_neg_of_pos (hgap.2 ?_) (by norm_num)⟩
  · rcases le_total (B u) b with h' | h'
    · have hj := (mul_le_mul_of_nonneg_left h' hd.le).trans_lt
        ((mul_lt_mul_of_pos_right (dm h₀) hb).trans_eq hm)
      exact .inl (h.sM_mul_fM_KM ▸ mul_lt_mul_of_pos_left
        (h.fM_strictAntiOn hz.le h.C₀_lt_KM.le hj) hsM)
    · have hj := (hn.symm.trans_lt (mul_lt_mul_of_pos_right (dn h₀) hb)).trans_le
        (mul_le_mul_of_nonneg_left h' he.le)
      exact .inr (h.sN_mul_fN_KN ▸ mul_lt_mul_of_pos_left
        (h.fN_strictAntiOn hN.le hw.le hj) hsN)
  · rintro rfl
    rw [hB, hm, hn, h.sM_mul_fM_KM, h.sN_mul_fN_KN, sub_self, zero_div]
  · rcases le_total b (B u) with h' | h'
    · have hj := (hm.symm.trans_lt (mul_lt_mul_of_pos_right (dm h₀) hb)).trans_le
        (mul_le_mul_of_nonneg_left h' hd.le)
      exact .inl (h.sM_mul_fM_KM ▸ mul_lt_mul_of_pos_left
        (h.fM_strictAntiOn h.C₀_lt_KM.le hz.le hj) hsM)
    · have hj := (mul_le_mul_of_nonneg_left h' he.le).trans_lt
        ((mul_lt_mul_of_pos_right (dn h₀) hb).trans_eq hn)
      exact .inr (h.sN_mul_fN_KN ▸ mul_lt_mul_of_pos_left
        (h.fN_strictAntiOn hw.le hN.le hj) hsN)

private lemma smooth_data {x : State} {B : ℝ → ℝ} (hB : ContDiffAt ℝ 1 B a)
    (hf : ContDiffAt ℝ 1 M.fM (M.zM x)) (hg : ContDiffAt ℝ 1 M.fN (M.zN x))
    (hR : M.netReproductiveNumber x a = 1) :
    ContDiffAt ℝ 1 (M.branch B) a ∧ ContDiffAt ℝ 1 M.eggs x ∧
      ContDiffAt ℝ 1 M.selection (x, a) := by
  have hm : ContDiffAt ℝ 1 (fun z => M.fM (M.zM z)) x :=
    hf.comp x (f := M.zM) (by unfold zM; fun_prop)
  have hn : ContDiffAt ℝ 1 (fun z => M.fN (M.zN z)) x :=
    hg.comp x (f := M.zN) (by unfold zN; fun_prop)
  refine ⟨contDiffAt_pi.mpr fun i => ?_, ?_, ?_⟩
  · fin_cases i
    · exact hB
    · change ContDiffAt ℝ 1 (fun u => u * M.sM * B u) a
      fun_prop
    · change ContDiffAt ℝ 1 (fun u => (1 - u) * M.sN * B u) a
      fun_prop
  · unfold eggs
    exact (hm.mul (by fun_prop)).add (hn.mul (by fun_prop))
  · have hm' := hm.comp (x, a) (f := Prod.fst) contDiffAt_fst
    have hn' := hn.comp (x, a) (f := Prod.fst) contDiffAt_fst
    apply ContDiffAt.div
    · exact (contDiffAt_const.mul hm').sub (contDiffAt_const.mul hn')
    · exact contDiffAt_const.mul (((contDiffAt_snd.mul contDiffAt_const).mul hm').add
        (((contDiffAt_const.sub contDiffAt_snd).mul contDiffAt_const).mul hn'))
    · simp [hR]

private lemma nearby_continuity {x : State} {B : ℝ → ℝ} (hB : ContDiffAt ℝ 1 B a)
    (hX : ContDiffAt ℝ 1 (M.branch B) a) (he : ContDiffAt ℝ 1 M.eggs x)
    (hs : ContDiffAt ℝ 1 M.selection (x, a)) (k l W t : ℝ) :
    ∀ᶠ y in 𝓝 (x, a), ContinuousAt (M.darwinianMap t) y ∧
      ContinuousAt (M.energy B k l W a) y := by
  have hn : (1 : WithTop ℕ∞) ≠ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  filter_upwards [continuousAt_snd.eventually (hB.eventually hn),
    continuousAt_snd.eventually (hX.eventually hn), continuousAt_fst.eventually (he.eventually hn),
    hs.eventually hn] with y hb hx he' hs'
  have hg : ContinuousAt (fun z : State × ℝ => M.eggs z.1) y :=
    he'.continuousAt.comp continuousAt_fst
  have h₁ : ContinuousAt (fun z : State × ℝ => B z.2) y := hb.continuousAt.comp continuousAt_snd
  have h₂ : ContinuousAt (fun z : State × ℝ => M.branch B z.2) y :=
    hx.continuousAt.comp continuousAt_snd
  constructor
  · rw [show M.darwinianMap t = fun z => (M.ecoMap z.2 z.1, z.2 + t * M.selection z) from
      funext (M.darwinian_eq t)]
    refine ContinuousAt.prodMk (continuousAt_pi.mpr fun i => ?_)
      (continuousAt_snd.add (continuousAt_const.mul hs'.continuousAt))
    fin_cases i
    · exact hg
    · change ContinuousAt (fun z : State × ℝ => z.2 * M.sM * z.1 0) y
      fun_prop
    · change ContinuousAt (fun z : State × ℝ => (1 - z.2) * M.sN * z.1 0) y
      fun_prop
  · unfold energy tracking
    exact (((continuousAt_fst.dist h₂).add
      (continuousAt_const.mul ((show ContinuousAt (fun z : State × ℝ => z.1 0) y by
        fun_prop).dist h₁))).add (continuousAt_const.mul (hg.dist h₁))).add
          (continuousAt_const.mul (continuousAt_snd.dist continuousAt_const))

private lemma energy_controls (M : Model) (B : ℝ → ℝ) {x : State} {u k l W P : ℝ}
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hP : 0 ≤ P) (hW : P ≤ W)
    (h : dist (M.branch B u) (M.branch B a) ≤ P * dist u a) :
    dist (x, u) (M.branch B a, a) ≤ M.energy B k l W a (x, u) := by
  have h₁ := mul_nonneg hk (dist_nonneg (x := x 0) (y := B u))
  have h₂ := mul_nonneg hl (dist_nonneg (x := M.eggs x) (y := B u))
  have h₃ := dist_triangle x (M.branch B u) (M.branch B a)
  rw [Prod.dist_eq, max_le_iff]
  change dist x (M.branch B a) ≤ M.tracking B k l x u + (1 + W) * dist u a ∧
    dist u a ≤ M.tracking B k l x u + (1 + W) * dist u a
  unfold tracking
  unfold branch at h h₃ ⊢
  constructor
  · linarith [mul_le_mul_of_nonneg_right hW (dist_nonneg (x := u) (y := a)),
      dist_nonneg (x := u) (y := a)]
  · linarith [mul_nonneg (hP.trans hW) (dist_nonneg (x := u) (y := a)),
      dist_nonneg (x := x) (y := M.stages u (B u))]

private lemma decrease (h : M.Assumptions C A N K) (B : ℝ → ℝ) {x : State}
    {k l r P W L t u : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (hk' : 1 + l * r = k)
    (hl' : 1 + k = l) (hW : W = (1 + k + l) * P) (hw : 0 ≤ W)
    (hu : u ∈ Icc (0 : ℝ) 1) (ht : 0 < t) (hsmall : (1 + 2 * W) * L * t < 1)
    (hr : dist (x 0 * M.Q u (x 0)) (B u) ≤ r * dist (x 0) (B u))
    (hg : let g := M.selection (M.branch B u, u)
          (u < a → 0 < g) ∧ (u = a → g = 0) ∧ (a < u → g < 0))
    (hn : t * |M.selection (M.branch B u, u)| ≤ dist u a)
    (hL : dist (M.selection (x, u)) (M.selection (M.branch B u, u)) ≤
      L * dist x (M.branch B u))
    (hP : let v := u + t * M.selection (x, u)
          dist (M.branch B u) (M.branch B v) ≤ P * dist u v)
    (hne : (x, u) ≠ (M.branch B a, a)) :
    M.energy B k l W a (M.darwinianMap t (x, u)) < M.energy B k l W a (x, u) := by
  let v := u + t * M.selection (x, u)
  have h₁ := M.tracking_step h B x u hu hl hk' hl' hr
  have h₂ := M.tracking_shift B (M.ecoMap u x) (u := u) (v := v) hk hl hP
  rw [← hW] at h₂
  obtain ⟨hd, hmove⟩ := trait_step ht hL hg hn
  rw [darwinian_eq]
  apply energy_drop hw dist_nonneg (abs_nonneg _) ht hsmall _ hd
  · intro he
    have hne' : u ≠ a := by
      rintro rfl
      exact hne (Prod.ext (dist_eq_zero.mp he) rfl)
    rcases hne'.lt_or_gt with hlt | hlt
    · exact abs_pos.mpr (hg.1 hlt).ne'
    · exact abs_pos.mpr (hg.2.2 hlt).ne
  · have h₃ := mul_le_mul_of_nonneg_left hmove hw
    change M.tracking B k l (M.ecoMap u x) v + dist x (M.branch B u) ≤ _
    unfold branch at h₃ ⊢
    unfold v at h₂ ⊢
    linarith only [h₁, h₂, h₃]

private lemma slow_stability (h : M.Assumptions C A N K) (hp : M.p * M.sN < M.sM)
    (hq : M.q * M.sM < M.sN) (ha : a ∈ Ioo (0 : ℝ) 1) (hb : 0 < b)
    (hm : M.d₁ a * b = K) (hn : M.d₂ a * b = N)
    (hf : ContDiffAt ℝ 1 M.fM K) (hg : ContDiffAt ℝ 1 M.fN N)
    (hfix : ∀ t, IsFixedPt (M.darwinianMap t) (M.stages a b, a)) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ → IsLocallyAsymptoticallyStableOn (M.darwinianMap t)
      (Ici 0 ×ˢ Icc 0 1) (M.stages a b, a) := by
  obtain ⟨B, hB, hc, hroot, r, hr, hcontract⟩ := local_branch h ha hb hm hn hf hg
  let X := M.branch B
  have hxa : X a = M.stages a b := by simp [X, branch, hB]
  rw [← hxa] at hfix ⊢
  have hz : M.zM (X a) = K := by rw [hxa, (M.stages_values a b).1, hm]
  have hw : M.zN (X a) = N := by rw [hxa, (M.stages_values a b).2.1, hn]
  have hR : M.netReproductiveNumber (X a) a = 1 := by
    rw [hxa, (M.stages_values a b).2.2, ← hB]
    exact hroot.self_of_nhds
  obtain ⟨hX, he, hs⟩ := smooth_data hc (hz.symm ▸ hf) (hw.symm ▸ hg) hR
  let D (u : ℝ) := M.selection (X u, u)
  have hD : ContDiffAt ℝ 1 D a := hs.comp a (f := fun u => (X u, u)) (hX.prodMk contDiffAt_id)
  have hzero : D a = 0 := by
    dsimp only [D, selection]
    rw [hz, hw, h.sM_mul_fM_KM, h.sN_mul_fN_KN, sub_self, zero_div]
  obtain ⟨P, U, hU, hP⟩ := hX.exists_lipschitzOnWith
  obtain ⟨L, S, hS, hL⟩ := hs.exists_lipschitzOnWith
  obtain ⟨J, T, hT, hJ⟩ := hD.exists_lipschitzOnWith
  let l := 2 / (1 - r)
  let k := l - 1
  have hl : 0 ≤ l := (div_pos (by norm_num) (sub_pos.mpr hr.2)).le
  have hk' : 1 + l * r = k := by
    have heq : l * (1 - r) = 2 := div_mul_cancel₀ _ (sub_pos.mpr hr.2).ne'
    unfold k
    linarith
  have hk : 0 ≤ k := hk' ▸ add_nonneg zero_le_one (mul_nonneg hl hr.1.le)
  have hl' : 1 + k = l := by unfold k; ring
  let W := (1 + k + l) * (P : ℝ)
  have hPW : (P : ℝ) ≤ W := le_mul_of_one_le_left P.coe_nonneg (by linarith)
  have hW := P.coe_nonneg.trans hPW
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_mul_lt (one_pos : (0 : ℝ) < 1)
    ((1 + 2 * W) * (L : ℝ) + (J : ℝ))
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  have hsize : ((1 + 2 * W) * (L : ℝ) + (J : ℝ)) * t < 1 :=
    (mul_le_mul_of_nonneg_left htδ.le (by positivity)).trans_lt hδ'
  have hsmall : (1 + 2 * W) * (L : ℝ) * t < 1 := by
    linarith [mul_nonneg J.coe_nonneg ht.le]
  have hJt : t * (J : ℝ) ≤ 1 := by
    linarith [mul_nonneg (mul_nonneg (show 0 ≤ 1 + 2 * W by positivity) L.coe_nonneg) ht.le]
  have hcont := nearby_continuity hc hX he hs k l W t
  have hsa : X a 0 = B a := rfl
  have hea : M.eggs (X a) = B a :=
    (congrArg (fun y : State × ℝ => y.1 0) (hfix t).eq).trans hsa
  refine stable_of_decay (V := M.energy B k l W a) _ (hfix t).eq ?_ hcont ?_ ?_
  · change M.tracking B k l (X a) a + (1 + W) * dist a a = 0
    unfold tracking
    rw [hea, hsa, show M.stages a (B a) = X a from rfl]
    simp
  · filter_upwards [(continuousAt_snd (p := (X a, a))).eventually_mem hU] with y hy
    exact M.energy_controls B hk hl P.coe_nonneg hPW (hP.dist_le_mul _ hy _ (mem_of_mem_nhds hU))
  · have h₁ : ∀ᶠ u in 𝓝 a, C < M.d₁ u * B u := by
      have c : ContinuousAt (fun u => M.d₁ u * B u) a :=
        (show ContinuousAt M.d₁ a by unfold d₁; fun_prop).mul hc.continuousAt
      exact c.eventually (lt_mem_nhds (by simpa only [hB, hm] using h.C₀_lt_KM))
    have h₂ : ∀ᶠ u in 𝓝 a, 0 < M.d₂ u * B u := by
      have c : ContinuousAt (fun u => M.d₂ u * B u) a :=
        (show ContinuousAt M.d₂ a by unfold d₂; fun_prop).mul hc.continuousAt
      have hN := pos_of_mul_pos_right (h.C₀_pos.trans h.C₀_lt_p_mul_KN) h.p_pos.le
      exact c.eventually (lt_mem_nhds (by simpa only [hB, hn] using hN))
    have hy : Tendsto (fun y : State × ℝ => (y.2, y.1 0)) (𝓝 (X a, a)) (𝓝 (a, b)) := by
      have hc' : ContinuousAt (fun y : State × ℝ => (y.2, y.1 0)) (X a, a) := by fun_prop
      simpa only [hsa, hB] using hc'.tendsto
    have hz' : Tendsto (fun y : State × ℝ => (X y.2, y.2)) (𝓝 (X a, a)) (𝓝 (X a, a)) :=
      (hX.continuousAt.prodMk_nhds continuousAt_id).comp continuousAt_snd.tendsto
    have hF := (hcont.self_of_nhds.1.tendsto)
    rw [(hfix t).eq] at hF
    have hu := continuousAt_snd (p := (X a, a))
    filter_upwards [hu.eventually_mem (Ioo_mem_nhds ha.1 ha.2), hu.eventually h₁,
      hu.eventually h₂, hu.eventually hroot, hy.eventually hcontract, hu.eventually_mem hU,
      hF.eventually (hu.eventually_mem hU), hu.eventually_mem hT, eventually_mem_set.mpr hS,
      hz'.eventually (eventually_mem_set.mpr hS)] with y huy hcy hny hry hdy hUy hUv hTy hSy hSx
    intro hne
    refine decrease h B hk hl hk' hl' rfl hW (Ioo_subset_Icc_self huy) ht hsmall hdy
      (inward h hp hq hb hm hn B hB huy hcy hny hry) ?_ ?_ ?_ hne
    · have hj := hJ.dist_le_mul y.2 hTy a (mem_of_mem_nhds hT)
      rw [hzero, Real.dist_eq, sub_zero] at hj
      refine (mul_le_mul_of_nonneg_left hj ht.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_of_le_one_left dist_nonneg hJt
    · simpa only [dist_prod_same_right] using hL.dist_le_mul (y.1, y.2) hSy (X y.2, y.2) hSx
    · rw [darwinian_eq] at hUv
      exact hP.dist_le_mul _ hUy _ hUv

private lemma ess_stability (h : M.Assumptions C A N K) (hp : M.p * M.sN < M.sM)
    (hq : M.q * M.sM < M.sN) (ha : a ∈ Ioo (0 : ℝ) 1) (hb : 0 < M.essState K N 0)
    (hf : ContDiffAt ℝ 1 M.fM K) (hg : ContDiffAt ℝ 1 M.fN N)
    (hfix : ∀ t, IsFixedPt (M.darwinianMap t) (M.essState K N, a)) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ → IsLocallyAsymptoticallyStableOn (M.darwinianMap t)
      (Ici 0 ×ˢ Icc 0 1) (M.essState K N, a) := by
  let x := M.essState K N
  have he : M.ecoMap a x = x := congrArg Prod.fst (hfix 0).eq
  have hx : M.stages a (x 0) = x := by
    funext i
    fin_cases i
    · rfl
    · exact congrFun he 1
    · exact congrFun he 2
  have hpq : 1 - M.p * M.q ≠ 0 := by nlinarith [h.p_pos, h.p_lt_one, h.q_pos, h.q_lt_one]
  have hm : M.d₁ a * x 0 = K := by
    rw [← (M.stages_values a (x 0)).1, hx]
    change (K - M.p * N) / (1 - M.p * M.q) + M.p *
      ((N - M.q * K) / (1 - M.p * M.q)) = K
    rw [← mul_div_assoc, ← add_div, div_eq_iff hpq]
    ring
  have hn : M.d₂ a * x 0 = N := by
    rw [← (M.stages_values a (x 0)).2.1, hx]
    change (N - M.q * K) / (1 - M.p * M.q) + M.q *
      ((K - M.p * N) / (1 - M.p * M.q)) = N
    rw [← mul_div_assoc, ← add_div, div_eq_iff hpq]
    ring
  have hfix' : ∀ t, IsFixedPt (M.darwinianMap t) (M.stages a (x 0), a) := by
    rw [hx]
    exact hfix
  have hs := slow_stability h hp hq ha (b := x 0) hb hm hn hf hg hfix'
  rw [hx] at hs
  exact hs

open scoped ContDiff

/-- **Evolutionarily stable fraction under a migrant Allee effect.** Assume the fertility,
competition and carrying capacity conditions in `Assumptions` with smooth fertilities,
strictly decreasing resident fertility, $q s_M < s_N$, $p s_N < s_M$, and at most one
root of $Q_φ(x)=1$ in $(0,C/d_1(φ))$ for each interior fraction. The hypothesis
`_habove` retains the requirement that migrant fertility exceeds one somewhere above $A$.
The proof only needs the normalized fertility to exceed one at the mode, already part of
`Assumptions`. Extinction is unstable below `extinctionThreshold` and locally asymptotically
stable above it, where a nonzero stable equilibrium coexists with extinction.

If the migrant and resident capacities $K,N$ satisfy $qK<N$ and $pN<K$, the fraction
$φ^*=ρ/(ρ+s_M/s_N)$ with $ρ=(K-pN)/(N-qK)$ is `essFraction K N`. At this fraction,
`essState K N` is the unique stable positive ecological fixed point. Together they form
an equilibrium for every positive evolutionary variance and are locally asymptotically
stable for all sufficiently small positive variances. This fraction is the unique
evolutionarily stable strategy and the unique ideal free fraction. Stability is relative
to nonnegative population states and, for the joint map, fractions in $[0,1]$.

Source: Yogesh Trivedi, Ram Singh and Anushaya Mohapatra, "The evolutionary stability of
partial migration with Allee effects", Journal of Difference Equations and Applications 30
(2024), 1172–1193, <https://doi.org/10.1080/10236198.2024.2339334>; numbering as in
arXiv:2203.00321: Theorems 2.10, 3.1, 3.3 and 4.2. (not read; unverified) -/
public theorem evolutionarily_stable_fraction_of_migrants_under_a_migrant_allee_effect
    (h : M.Assumptions C A N K) (hf : ContDiffOn ℝ ∞ M.fM (Ici 0))
    (_habove : ∃ z > A, 1 < M.fM z) (hg : ContDiffOn ℝ ∞ M.fN (Ici 0))
    (hq : M.q * M.sM < M.sN) (hp : M.p * M.sN < M.sM)
    (hroot : ∀ φ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo 0 (C / M.d₁ φ), ∀ y ∈ Ioo 0 (C / M.d₁ φ),
      M.Q φ x = 1 → M.Q φ y = 1 → x = y) :
    (M.extinctionThreshold ∈ Ioo (0 : ℝ) 1 ∧
      (∀ φ ∈ Ico 0 M.extinctionThreshold, ¬ IsLyapunovStableOn (M.ecoMap φ) (Ici 0) 0) ∧
      ∀ φ ∈ Ioc M.extinctionThreshold 1,
        IsLocallyAsymptoticallyStableOn (M.ecoMap φ) (Ici 0) 0 ∧
        ∃ x ∈ Ici (0 : Fin 3 → ℝ), x ≠ 0 ∧ IsFixedPt (M.ecoMap φ) x ∧
          IsLocallyAsymptoticallyStableOn (M.ecoMap φ) (Ici 0) x) ∧
    (M.q * K < N → M.p * N < K →
      let φ := M.essFraction K N
      let x := M.essState K N
      φ ∈ Ioo (0 : ℝ) 1 ∧ (∀ i, 0 < x i) ∧
      (∀ σsq > 0, IsFixedPt (M.darwinianMap σsq) (x, φ)) ∧
      IsFixedPt (M.ecoMap φ) x ∧ IsLocallyAsymptoticallyStableOn (M.ecoMap φ) (Ici 0) x ∧
      (∀ y : Fin 3 → ℝ, (∀ i, 0 < y i) → IsLyapunovStableOn (M.ecoMap φ) (Ici 0) y → y = x) ∧
      (∃ δ > 0, ∀ σsq, 0 < σsq → σsq < δ → IsLocallyAsymptoticallyStableOn
        (M.darwinianMap σsq) (Ici 0 ×ˢ Icc 0 1) (x, φ)) ∧
      (∀ u, M.IsEvolutionarilyStable u ↔ u = φ) ∧ (∀ u, M.IsIdealFree u ↔ u = φ)) := by
  obtain ⟨he, hs⟩ := extinction_threshold_and_evolutionarily_stable_fraction h
  refine ⟨he, ?_⟩
  intro hK hN φ x
  obtain ⟨ha, hx, hfix, heco, hunique, hess, hfree⟩ := hs hK hN
  have h₁ := h.C₀_pos.trans h.C₀_lt_KM
  have h₂ := pos_of_mul_pos_right (h.C₀_pos.trans h.C₀_lt_p_mul_KN) h.p_pos.le
  have hslow := ess_stability h hp hq ha (hx 0)
    ((hf.contDiffAt (Ici_mem_nhds h₁)).of_le (by simp))
    ((hg.contDiffAt (Ici_mem_nhds h₂)).of_le (by simp)) hfix
  refine ⟨ha, hx, fun t _ => hfix t, congrArg Prod.fst (hfix 0).eq, heco,
    hunique (hroot φ ha), hslow, ?_, hfree⟩
  intro u
  refine ⟨hess u, ?_⟩
  rintro rfl
  exact ⟨x, ⟨Ioo_subset_Icc_self ha, fun i => (hx i).le,
    fun heq => (hx 0).ne' (congrFun heq 0), heco⟩, hslow⟩

end Domains.Biology.Ecology.PartialMigrationAllee.Model

end
