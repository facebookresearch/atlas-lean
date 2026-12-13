/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Tactic.Linarith

/-!
# Recovering a derivative on a dense Gδ set

For real functions the mean value theorem detects small derivative errors inside every
interval of positive length from function values at two of its points. Continuity of the
derivatives turns these witnesses into open sets, and the Baire theorem allows arbitrarily
late witnesses at one point.
-/

public section

open Set Filter Metric
open scoped Topology

namespace MathlibExt.DerivativeRecovery

/-- **Real derivatives recover the limiting derivative along subsequences on a dense Gδ set.**
Let $f_n,F:\mathbb R\to\mathbb R$ have continuous derivatives, and suppose $f_n$ tends to $F$
pointwise on a dense set. The set of $x$ for which $F'(x)$ is a subsequential limit of
$f_n'(x)$ is dense and $G_\delta$. The subsequence may depend on $x$.

Source: proved here. Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.21, p. 245,
https://www.jirka.org/ra/, gives specific sequences for which taking derivatives and taking
limits do not commute everywhere. The dense-$G_\delta$ assertion is a separate result. -/
theorem dense_isGdelta_derivative_cluster_set {D : Set ℝ} (hD : Dense D)
    {f df : ℕ → ℝ → ℝ} {F dF : ℝ → ℝ} (hf : ∀ n x, HasDerivAt (f n) (df n x) x)
    (hF : ∀ x, HasDerivAt F (dF x) x) (hc : ∀ n, Continuous (df n)) (hC : Continuous dF)
    (hv : ∀ x ∈ D, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x))) :
    let S := {x | MapClusterPt (dF x) atTop (fun n ↦ df n x)}
    Dense S ∧ IsGδ S := by
  let r (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  let U (k : ℕ) := ⋃ n ≥ k, {x : ℝ | dist (dF x) (df n x) < r k}
  have ho (k : ℕ) : IsOpen (U k) := isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦
    isOpen_lt (hC.dist (hc n)) continuous_const
  have hd (k : ℕ) : Dense (U k) := by
    apply dense_iff_exists_between.mpr; intro a b hab
    obtain ⟨u, hu, hau, hub⟩ := hD.exists_between hab
    obtain ⟨v, hvD, huv, hvb⟩ := hD.exists_between hub
    let q (n : ℕ) := ((f n v - F v) - (f n u - F u)) / (v - u)
    have hq : Tendsto q atTop (𝓝 0) := by
      simpa [q] using (((hv v hvD).sub_const (F v)).sub ((hv u hu).sub_const (F u))).div_const (v-u)
    obtain ⟨n, hn, he⟩ :=
      ((eventually_ge_atTop k).and (Metric.tendsto_nhds.mp hq (r k) (hr k))).exists
    have hder (x : ℝ) : HasDerivAt (fun y ↦ f n y - F y) (df n x - dF x) x :=
      (hf n x).fun_sub (hF x)
    obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope _ (fun y ↦ df n y - dF y) huv
      (continuous_iff_continuousAt.mpr fun y ↦ (hder y).continuousAt).continuousOn
      (fun y _ ↦ hder y)
    refine ⟨x, mem_iUnion₂.mpr ⟨n, hn, ?_⟩, hau.trans hx.1, hx.2.trans hvb⟩
    change dist (dF x) (df n x) < r k
    rw [Real.dist_eq, abs_sub_comm, heq]; simpa only [Real.dist_eq, sub_zero] using he
  have eq : {x | MapClusterPt (dF x) atTop (fun n ↦ df n x)} = ⋂ k, U k := by
    ext x; change MapClusterPt (dF x) atTop (fun n ↦ df n x) ↔ _
    rw [mapClusterPt_atTop_iff_forall_mem_closure, mem_iInter]
    constructor
    · intro h k
      obtain ⟨_, ⟨n, hn, rfl⟩, he⟩ := Metric.mem_closure_iff.mp (h k) (r k) (hr k)
      exact mem_iUnion₂.mpr ⟨n, hn, he⟩
    · intro h N; apply Metric.mem_closure_iff.mpr; intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨n, hn, he⟩ := mem_iUnion₂.mp (h (max k N))
      have hrad : r (max k N) ≤ r k := one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_left k N) 1)
      exact ⟨df n x, mem_image_of_mem _ (show n ∈ Ici N from (le_max_right k N).trans hn),
        (show dist (dF x) (df n x) < r (max k N) from he).trans_le hrad |>.trans hk⟩
  dsimp only
  rw [eq]; exact ⟨dense_iInter_of_isOpen_nat ho hd, IsGδ.iInter_of_isOpen ho⟩

/-- **A pointwise derivative limit agrees with the limiting derivative at its continuity points.**
Suppose real $C^1$ functions $f_n$ converge to a real $C^1$ function $F$ on a dense subset
of the line, and $f_n'$ converges pointwise everywhere to $g$. The equality set of $g$ and
$F'$ is dense and $G_\delta$, and contains every point where $g$ is continuous.

Source: proved here. Related: Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.21(e),
p. 245, https://www.jirka.org/ra/, asks about a particular pointwise derivative limit which
is discontinuous at rational arguments. -/
theorem derivative_limit_agreement {D : Set ℝ} (hD : Dense D) {f df : ℕ → ℝ → ℝ}
    {F dF g : ℝ → ℝ} (hf : ∀ n x, HasDerivAt (f n) (df n x) x)
    (hF : ∀ x, HasDerivAt F (dF x) x) (hc : ∀ n, Continuous (df n)) (hC : Continuous dF)
    (hv : ∀ x ∈ D, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x)))
    (hg : ∀ x, Tendsto (fun n ↦ df n x) atTop (𝓝 (g x))) :
    Dense {x | g x = dF x} ∧ IsGδ {x | g x = dF x} ∧ ∀ x, ContinuousAt g x → g x = dF x := by
  have H := dense_isGdelta_derivative_cluster_set hD hf hF hc hC hv
  have eq : {x | MapClusterPt (dF x) atTop (fun n ↦ df n x)} = {x | g x = dF x} := by
    ext x; constructor
    · intro hx
      obtain ⟨φ, hφ, he⟩ := (show MapClusterPt (dF x) atTop _ from hx).tendsto_subseq
      exact tendsto_nhds_unique ((hg x).comp hφ.tendsto_atTop) he
    · intro hx
      change MapClusterPt (dF x) atTop (fun n ↦ df n x)
      rw [← (show g x = dF x from hx)]; exact (hg x).mapClusterPt
  dsimp only at H; rw [eq] at H
  refine ⟨H.1, H.2, fun x hx ↦ sub_eq_zero.mp ?_⟩
  apply (isClosed_singleton (x := (0 : ℝ))).mem_of_frequently_of_tendsto _ (hx.sub hC.continuousAt)
  exact (mem_closure_iff_frequently.mp (H.1 x)).mono fun y hy ↦ sub_eq_zero.mpr hy

/-- **Uniformly vanishing complex curves can have derivative of norm one everywhere.**
There are complex-valued $C^1$ functions on the real line converging uniformly to zero whose
real-parameter derivatives all have norm one at every point.

Source: proved here. Compare Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.21,
p. 245, https://www.jirka.org/ra/, which concerns real-valued functions. -/
theorem exists_uniformly_null_complex_unit_speed :
    ∃ f : ℕ → ℝ → ℂ, (∀ n, ContDiff ℝ 1 (f n)) ∧ TendstoUniformly f (fun _ ↦ 0) atTop ∧
      ∀ n x, ‖deriv (f n) x‖ = 1 := by
  let c (n : ℕ) : ℂ := n + 1
  let f (n : ℕ) (x : ℝ) := Complex.exp ((x : ℂ) * c n * Complex.I) / c n
  have hn (n : ℕ) : ‖c n‖ = (n : ℝ) + 1 := by
    change ‖(n : ℂ) + 1‖ = _
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hne (n : ℕ) : c n ≠ 0 := norm_pos_iff.mp (by rw [hn]; positivity)
  have circle (n : ℕ) (x : ℝ) : ‖Complex.exp ((x : ℂ) * c n * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]; simp [c, Complex.mul_re, Complex.mul_im]
  have hcoe : ContDiff ℝ 1 (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
  refine ⟨f, fun n ↦ by dsimp [f]; fun_prop, Metric.tendstoUniformly_iff.mpr (fun ε hε ↦ ?_), ?_⟩
  · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn' x
    simpa only [dist_zero_left, f, norm_div, circle, hn] using hn'
  · intro n x
    have h := (((((hasDerivAt_id (x : ℂ)).mul_const (c n)).mul_const Complex.I).cexp).div_const
      (c n)).comp_ofReal
    have hd : HasDerivAt (f n) (Complex.exp ((x : ℂ) * c n * Complex.I) * Complex.I) x := by
      convert h using 1 <;> dsimp [f]; field_simp [hne n]
    rw [hd.deriv, norm_mul, circle, Complex.norm_I, one_mul]

end MathlibExt.DerivativeRecovery
