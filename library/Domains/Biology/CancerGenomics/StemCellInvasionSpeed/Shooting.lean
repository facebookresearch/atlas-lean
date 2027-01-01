/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StemCellInvasionSpeed.Reaction
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shooting trajectories and dependence on the wave speed

Write the travelling-wave equation as a first-order system with `p = -u'`. The extension
of the reaction makes this system globally Lipschitz. To compare different speeds use the
limiting trajectory as an approximate solution on a fixed compact time interval.
-/

open Set Filter Topology
open scoped NNReal
open MathlibExt.Analysis.ODE.MaximalSolutionWanted

namespace Domains.Biology.CancerGenomics.StemCellInvasionSpeed

noncomputable section

/-- A trajectory at speed `c` satisfies `u' = -p` and `d p' = f(u) - c p` on the full line. -/
public structure Shot (P : Law) (c : ℝ) where
  u : ℝ → ℝ
  p : ℝ → ℝ
  du : ∀ t, HasDerivAt u (-p t) t
  dp : ∀ t, HasDerivAt p ((P.f (u t) - c * p t) / P.d) t

namespace Shot

variable {P : Law} {c c' x y t : ℝ}

private def field (P : Law) (c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-z.2, (P.f z.1 - c * z.2) / P.d)

private def bound (P : Law) (c : ℝ) := 1 + ((P.L : ℝ) + |c|) / P.d

private theorem one_le_bound (P : Law) (c : ℝ) : 1 ≤ bound P c := by
  have := P.hd
  exact le_add_of_nonneg_right (by positivity)

private theorem field_lip (P : Law) (c : ℝ) :
    LipschitzWith (bound P c).toNNReal (field P c) := by
  have hd := P.hd
  have hK := one_le_bound P c
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ (by linarith), Prod.dist_eq]
  have hx : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hy : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  apply max_le
  · change dist (-x.2) (-y.2) ≤ _
    rw [dist_neg_neg]
    exact hy.trans (le_mul_of_one_le_left dist_nonneg hK)
  · have hf := (P.lip.dist_le_mul x.1 y.1).trans (mul_le_mul_of_nonneg_left hx P.L.coe_nonneg)
    rw [Real.dist_eq] at hf hy
    simp only [field, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hd]
    rw [show P.f x.1 - c * x.2 - (P.f y.1 - c * y.2) =
      P.f x.1 - P.f y.1 - c * (x.2 - y.2) by ring]
    calc
      _ ≤ (|P.f x.1 - P.f y.1| + |c * (x.2 - y.2)|) / P.d :=
        div_le_div_of_nonneg_right (abs_sub _ _) hd.le
      _ ≤ (P.L * dist x y + |c| * dist x y) / P.d := by
        rw [abs_mul]
        exact div_le_div_of_nonneg_right
          (add_le_add hf (mul_le_mul_of_nonneg_left hy (abs_nonneg c))) hd.le
      _ = ((P.L : ℝ) + |c|) / P.d * dist x y := by ring
      _ ≤ bound P c * dist x y := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) dist_nonneg

/-- The phase point of a trajectory. -/
@[expose] public def state (U : Shot P c) (t : ℝ) : ℝ × ℝ := (U.u t, U.p t)

private theorem deriv_state (U : Shot P c) (t : ℝ) :
    HasDerivAt U.state (field P c (U.state t)) t := (U.du t).prodMk (U.dp t)

/-- The phase point depends continuously on the spatial coordinate. -/
public theorem continuous (U : Shot P c) : Continuous U.state :=
  continuous_iff_continuousAt.mpr fun t => (deriv_state U t).continuousAt

/-- Translate a trajectory to put its value at `s` at the origin. -/
@[expose] public def shift (U : Shot P c) (s : ℝ) : Shot P c where
  u t := U.u (t + s)
  p t := U.p (t + s)
  du t := (U.du _).comp_add_const t s
  dp t := (U.dp _).comp_add_const t s

private theorem flow (P : Law) (c t : ℝ) (z : ℝ × ℝ) :
    ∃! v : ℝ → ℝ × ℝ, v t = z ∧ ∀ s, HasDerivAt v (field P c (v s)) s := by
  have hc := (field_lip P c).continuous
  exact ode_global_exists_of_global_lipschitz (fun _ => field P c) t z _
    (hc.comp continuous_snd) (fun _ => field_lip P c)

/-- At any speed the initial height and negative slope prescribe a whole trajectory.
This is `ode_global_exists_of_global_lipschitz` applied to the two-dimensional field. -/
public theorem exists_shot (P : Law) (c x y : ℝ) :
    ∃ U : Shot P c, U.u 0 = x ∧ U.p 0 = y := by
  obtain ⟨v, ⟨hv, he⟩, _⟩ := flow P c 0 (x, y)
  exact ⟨⟨fun t => (v t).1, fun t => (v t).2,
    fun t => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (he t),
    fun t => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (he t)⟩,
    congrArg Prod.fst hv, congrArg Prod.snd hv⟩

/-- Two trajectories of the same law and speed which agree in both components at a common
coordinate agree everywhere. -/
public theorem unique {U V : Shot P c} (hu : U.u t = V.u t) (hp : U.p t = V.p t) :
    U.state = V.state :=
  (flow P c t (V.state t)).unique ⟨Prod.ext hu hp, deriv_state U⟩ ⟨rfl, deriv_state V⟩

/-- The stationary trajectory at a zero of the reaction. -/
@[expose] public def rest (P : Law) (c x : ℝ) (hx : P.f x = 0) : Shot P c where
  u _ := x
  p _ := 0
  du t := by simpa using hasDerivAt_const t x
  dp t := by simpa [hx] using hasDerivAt_const t (0 : ℝ)

private theorem field_error (P : Law) (c c' : ℝ) (z : ℝ × ℝ) :
    dist (field P c z) (field P c' z) = |c' - c| * |z.2| / P.d := by
  rw [Prod.dist_eq]
  dsimp only [field]
  rw [dist_self, max_eq_right dist_nonneg, Real.dist_eq, ← sub_div,
    show P.f z.1 - c * z.2 - (P.f z.1 - c' * z.2) = (c' - c) * z.2 by ring,
    abs_div, abs_mul, abs_of_pos P.hd]

private theorem forward {X Y : ℝ → ℝ × ℝ} {A B : ℝ × ℝ → ℝ × ℝ} {K δ R : ℝ}
    (hK : 0 < K) (hδ : 0 ≤ δ) (ha : LipschitzWith K.toNNReal A)
    (hx : ∀ s, HasDerivAt X (A (X s)) s) (hy : ∀ s, HasDerivAt Y (B (Y s)) s)
    (he : ∀ s ∈ Icc 0 R, dist (B (Y s)) (A (Y s)) ≤ δ) (ht : t ∈ Icc 0 R) :
    dist (X t) (Y t) ≤ gronwallBound (dist (X 0) (Y 0)) K δ R := by
  have gr := dist_le_of_approx_trajectories_ODE (v := fun _ => A)
    (f := X) (g := Y) (f' := fun t => A (X t)) (g' := fun t => B (Y t))
    (εf := 0) (εg := δ) (fun _ => ha)
    (fun t _ => (hx t).continuousAt.continuousWithinAt)
    (fun t _ => (hx t).hasDerivWithinAt) (fun t _ => (dist_self _).le)
    (fun t _ => (hy t).continuousAt.continuousWithinAt)
    (fun t _ => (hy t).hasDerivWithinAt) (fun t h => he t ⟨h.1, h.2.le⟩) le_rfl t ht
  rw [Real.coe_toNNReal _ hK.le, zero_add, sub_zero] at gr
  exact gr.trans (gronwallBound_mono dist_nonneg hδ hK.le ht.2)

private theorem two_sided {X Y : ℝ → ℝ × ℝ} {A B : ℝ × ℝ → ℝ × ℝ} {K δ R : ℝ}
    (hK : 0 < K) (hδ : 0 ≤ δ) (ha : LipschitzWith K.toNNReal A)
    (hx : ∀ s, HasDerivAt X (A (X s)) s) (hy : ∀ s, HasDerivAt Y (B (Y s)) s)
    (he : ∀ s, |s| ≤ R → dist (B (Y s)) (A (Y s)) ≤ δ) (ht : |t| ≤ R) :
    dist (X t) (Y t) ≤ gronwallBound (dist (X 0) (Y 0)) K δ R := by
  rcases le_total 0 t with h | h
  · exact forward hK hδ ha hx hy
      (fun s hs => he s (by rw [abs_of_nonneg hs.1]; exact hs.2))
      ⟨h, (le_abs_self t).trans ht⟩
  have rev {U : ℝ → ℝ × ℝ} {C : ℝ × ℝ → ℝ × ℝ} (hu : ∀ z, HasDerivAt U (C (U z)) z)
      (s : ℝ) : HasDerivAt (fun z => U (-z)) ((-C) (U (-s))) s := by
    simpa [Function.comp_def] using (hu (-s)).scomp s (hasDerivAt_id' s).neg
  have err (s : ℝ) (hs : s ∈ Icc 0 R) : dist ((-B) (Y (-s))) ((-A) (Y (-s))) ≤ δ := by
    rw [Pi.neg_apply, Pi.neg_apply, dist_neg_neg]
    exact he _ (by rw [abs_neg, abs_of_nonneg hs.1]; exact hs.2)
  have ht' : -t ∈ Icc 0 R := ⟨neg_nonneg.mpr h, (neg_le_abs _).trans ht⟩
  simpa using forward (X := fun s => X (-s)) (Y := fun s => Y (-s))
    (A := -A) (B := -B) hK hδ ha.neg (rev hx) (rev hy) err ht'

private theorem gronwall_limit {K δ e : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (hK : Tendsto K atTop (𝓝 k)) (hδ : Tendsto δ atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (R : ℝ) : Tendsto (fun n => gronwallBound (δ n) (K n) (e n) R) atTop (𝓝 0) := by
  have exp := (hK.mul_const R).rexp
  have ht := (hδ.mul exp).add ((he.div hK hk.ne').mul (exp.sub_const 1))
  simp only [zero_mul, zero_div, add_zero] at ht
  apply ht.congr'
  filter_upwards [hK.eventually (lt_mem_nhds hk)] with n hn
  rw [gronwallBound_of_K_ne_0 (ne_of_gt hn)]
  rfl

/-- Convergence of the speeds and the initial phase points implies uniform convergence of
the phase points on every bounded interval, including at negative coordinates. -/
public theorem compact_limit {v : ℕ → ℝ} (U : ∀ n, Shot P (v n)) (V : Shot P c)
    (hv : Tendsto v atTop (𝓝 c)) (hz : Tendsto (fun n => (U n).state 0) atTop (𝓝 (V.state 0)))
    (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s, |s| ≤ R → dist ((U n).state s) (V.state s) < ε := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    V.continuous.snd.continuousOn
  have hd := P.hd
  let e (n : ℕ) := |v n - c| * |M| / P.d
  have hk (z : ℝ) : 0 < bound P z := lt_of_lt_of_le zero_lt_one (one_le_bound P z)
  have hK : Tendsto (fun n => bound P (v n)) atTop (𝓝 (bound P c)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.add hv.abs).div_const _)
  have hδ := tendsto_iff_dist_tendsto_zero.mp hz
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (((hv.sub_const c).abs.mul_const |M|).div_const P.d)
  filter_upwards [(gronwall_limit (hk c) hK hδ he R).eventually (gt_mem_nhds hε)] with n hn
  intro s hs
  refine lt_of_le_of_lt (two_sided (hk (v n)) (show 0 ≤ e n by unfold e; positivity)
    (field_lip P _) (deriv_state (U n)) (deriv_state V) ?_ hs) hn
  intro t ht
  rw [field_error]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((Real.norm_eq_abs _).symm.trans_le ((hM _ (abs_le.mp ht)).trans (le_abs_self M)))
    (abs_nonneg _)) hd.le

end Shot

end

end Domains.Biology.CancerGenomics.StemCellInvasionSpeed
