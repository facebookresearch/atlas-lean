/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Module

/-!
# Termwise substitutions preserving ordered series

For real normed vector spaces, a single map applied to every term preserves convergence of
ordinary partial sums exactly when it agrees near zero with a continuous real-linear map.
Requiring every series of total zero to retain total zero instead forces global linearity.
The tests include conditionally convergent series and do not require completeness of the spaces.
-/

public section
noncomputable section

open Filter Finset Set Function Metric
open scoped Topology

namespace MathlibExt.SeriesSubstitution

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
private abbrev pref {G : Type*} [AddCommMonoid G] (a : ℕ → G) (n : ℕ) := ∑ i ∈ range n, a i

private lemma steps_zero {a : ℕ → E} {s : E} (h : Tendsto (pref a) atTop (𝓝 s)) :
    Tendsto a atTop (𝓝 0) := by
  have lim := (h.comp (tendsto_add_atTop_nat 1)).sub h
  simpa [comp_def, pref, sum_range_succ] using lim

private def vertices (u v : ℕ → E) (k : ℕ) : E :=
  if k % 3 = 1 then u (k/3) else if k % 3 = 2 then v (k/3) else 0

private lemma vertex_vals (u v : ℕ → E) (k : ℕ) :
    vertices u v (3*k) = 0 ∧ vertices u v (3*k+1) = u k ∧ vertices u v (3*k+2) = v k := by
  have d₁ : (3*k+1)/3 = k := by omega
  have d₂ : (3*k+2)/3 = k := by omega
  simp [vertices, d₁, d₂, show (3*k+1)%3 = 1 by omega, show (3*k+2)%3 = 2 by omega]

private lemma vertex_limit {u v : ℕ → E} (hu : Tendsto u atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 0)) : Tendsto (vertices u v) atTop (𝓝 0) := by
  have divlim : Tendsto (fun k : ℕ ↦ k/3) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n ↦ ⟨3*n, fun k hk ↦ by omega⟩
  apply NormedAddGroup.tendsto_nhds_zero.mpr; intro ε he
  filter_upwards [(NormedAddGroup.tendsto_nhds_zero.mp (hu.comp divlim) ε he),
    (NormedAddGroup.tendsto_nhds_zero.mp (hv.comp divlim) ε he)] with k hk hl
  dsimp only [vertices]; split_ifs <;> first | exact hk | exact hl | simpa using he

private abbrev NullTest (f : E → F) := ∀ a : ℕ → E, Tendsto (pref a) atTop (𝓝 0) →
  ∃ t, Tendsto (pref (f ∘ a)) atTop (𝓝 t)

private lemma probe {f : E → F} (h : NullTest f) {u v : ℕ → E}
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (f ∘ u) atTop (𝓝 0) ∧ ∃ t, Tendsto
      (pref fun n ↦ f (u n) + f (v n - u n) + f (-v n)) atTop (𝓝 t) := by
  let w := vertices u v
  let a n := w (n+1) - w n
  have eq n : pref a n = w n := by rw [pref, sum_range_sub]; simp [w, vertices]
  obtain ⟨t, ht⟩ := h a (by simpa only [show pref a = w from funext eq] using vertex_limit hu hv)
  have triples : Tendsto (fun n : ℕ ↦ 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by change n ≤ 3*n; omega) tendsto_id
  have at0 n : a (3*n) = u n := by simp only [a, w, (vertex_vals u v n).1,
    (vertex_vals u v n).2.1, sub_zero]
  have at1 n : a (3*n+1) = v n - u n := by
    dsimp only [a, w]; rw [(vertex_vals u v n).2.1, (vertex_vals u v n).2.2]
  have at2 n : a (3*n+2) = -v n := by
    dsimp only [a, w]; rw [show 3*n+2+1 = 3*(n+1) by omega, (vertex_vals u v (n+1)).1,
      (vertex_vals u v n).2.2, zero_sub]
  refine ⟨by simpa only [comp_def, at0] using (steps_zero ht).comp triples, t, ?_⟩
  have block n : pref (f ∘ a) (3*n) = pref (fun k ↦ f (u k) + f (v k-u k) + f (-v k)) n := by
    induction n with
    | zero => simp [pref]
    | succ n ih =>
      rw [Nat.mul_succ]; change pref (f ∘ a) (3*n+2+1) = _
      simp only [pref, sum_range_succ, comp_apply, at0, at1, at2] at ih ⊢
      rw [ih]; abel
  exact (ht.comp triples).congr' (.of_forall block)

private lemma amplify {Y : Type*} [PseudoMetricSpace Y] {o : Y} (d : Y → F) [NormedSpace ℝ F]
    (h : ∀ v : ℕ → Y, Tendsto v atTop (𝓝 o) → ∃ t, Tendsto (pref (d ∘ v)) atTop (𝓝 t)) :
    ∀ᶠ y in 𝓝 o, d y = 0 := by
  classical
  by_contra fail
  obtain ⟨v, lim, nz⟩ := exists_seq_forall_of_frequently (not_eventually.mp fail)
  choose k hk using fun n ↦ exists_nat_gt (1 / ‖d (v n)‖)
  let m n := k n + 1
  let T n := ∑ i ∈ range n, m i
  have succ n : T (n+1) = T n + m n := sum_range_succ ..
  have inc : StrictMono T := strictMono_nat_of_lt_succ fun n ↦ by rw [succ]; dsimp [m]; omega
  have ex j : ∃ n, j < T (n+1) := ⟨j, Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (inc.id_le _)⟩
  let idx j := Nat.find (ex j)
  have lo j : j < T (idx j+1) := Nat.find_spec (ex j)
  have lower n j (hj : T n ≤ j) : n ≤ idx j := by
    by_contra! bad; exact (lo j).not_ge ((inc.monotone (Nat.succ_le_of_lt bad)).trans hj)
  have slow : Tendsto idx atTop atTop := tendsto_atTop_atTop.mpr fun n ↦ ⟨T n, lower n⟩
  obtain ⟨_, out⟩ := h (v ∘ idx) (lim.comp slow)
  obtain ⟨N, hn⟩ := Metric.cauchySeq_iff.mp out.cauchySeq 1 zero_lt_one
  have near := hn (T (N+1)) ((inc.id_le N).trans (inc.monotone (Nat.le_succ N))) (T N) (inc.id_le N)
  have flat i (hi : i ∈ range (m N)) : idx (T N + i) = N := by
    apply le_antisymm _ (lower _ _ (Nat.le_add_right ..)); apply Nat.find_min' (ex _)
    rw [succ]; exact Nat.add_lt_add_left (mem_range.mp hi) _
  rw [dist_eq_norm, succ] at near; simp only [pref, sum_range_add, add_sub_cancel_left] at near
  have block : (∑ i ∈ range (m N), (d ∘ v ∘ idx) (T N+i)) = (m N) • d (v N) := by
    calc _ = ∑ _i ∈ range (m N), d (v N) := sum_congr rfl fun i hi ↦ by simp [flat i hi]
         _ = _ := by simp
  rw [block, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (by positivity)] at near
  have pos := norm_pos_iff.mpr (nz N)
  have far := (div_lt_iff₀ pos).mp (hk N)
  dsimp [m] at near; push_cast at near; nlinarith

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
private lemma local_data (f : E → F) (h : NullTest f) : Tendsto f (𝓝 0) (𝓝 0) ∧
    ∃ r > (0 : ℝ), ∀ x y : E, ‖x‖ < r → ‖y‖ < r → f (x+y) = f x + f y := by
  have cont := tendsto_nhds_iff_seq_tendsto.mpr (fun v hv ↦ (probe h hv hv).1)
  have f0 : f 0 = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := f 0) (f := atTop (α := ℕ)))
    (show Tendsto (fun _ : ℕ ↦ f 0) atTop (𝓝 0) from cont.comp tendsto_const_nhds)
  let d (z : E × E) := f z.1 + f (z.2 - z.1) + f (-z.2)
  have zero : ∀ᶠ z in 𝓝 (0 : E × E), d z = 0 := amplify d fun v hv ↦
    (probe h (continuous_fst.continuousAt.tendsto.comp hv)
      (continuous_snd.continuousAt.tendsto.comp hv)).2
  obtain ⟨R, hR, eq⟩ := Metric.eventually_nhds_iff.mp zero
  have tri (x y : E) (hx : ‖x‖ < R) (hy : ‖y‖ < R) : f x + f (y-x) + f (-y) = 0 :=
    eq (y := (x,y)) (by simpa [Prod.dist_eq, dist_zero_right] using max_lt hx hy)
  refine ⟨cont, R/2, by positivity, fun x y hx hy ↦ ?_⟩
  have s : ‖x+y‖ < R := by linarith [norm_add_le x y]
  have one := tri x (x+y) (by linarith) s
  have two := tri 0 (x+y) (by simpa using hR) s
  simp only [f0, zero_add, sub_zero, add_sub_cancel_left] at one two
  exact add_right_cancel (two.trans one.symm)

private lemma extend_germ (f : E → F) (cont : Tendsto f (𝓝 0) (𝓝 0)) {r : ℝ} (hr : 0 < r)
    (add : ∀ x y : E, ‖x‖ < r → ‖y‖ < r → f (x+y) = f x + f y) :
    ∃ L : E →L[ℝ] F, f =ᶠ[𝓝 0] L := by
  classical
  let shrink (n : ℕ) (x : E) := (1/2 : ℝ)^n • x
  let expand (n : ℕ) (x : E) := (2 : ℝ)^n • f (shrink n x)
  have tiny x : ∀ᶠ n in atTop, ‖shrink n x‖ < r := by
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).smul_const x
    exact NormedAddGroup.tendsto_nhds_zero.mp (by simpa [shrink] using lim) r hr
  have step n x (hn : ‖shrink (n+1) x‖ < r) : expand (n+1) x = expand n x := by
    have double : shrink (n+1) x + shrink (n+1) x = shrink n x := by
      dsimp [shrink]; rw [pow_succ]; module
    have d := add _ _ hn hn; rw [double] at d
    dsimp only [expand]; rw [d, pow_succ]; module
  have stable x : ∃ v, ∀ᶠ n in atTop, expand n x = v := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tiny x)
    refine ⟨expand N x, eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (step n x (hN _ (by omega))).trans ih
  choose g hg using stable
  have ag x y : g (x+y) = g x + g y := by
    obtain ⟨n, exy, ex, ey, bx, by'⟩ := ((hg (x+y)).and ((hg x).and ((hg y).and
      ((tiny x).and (tiny y))))).exists
    rw [← exy, ← ex, ← ey]; dsimp only [expand]
    rw [show shrink n (x+y) = shrink n x + shrink n y from smul_add .., add _ _ bx by', smul_add]
  let A : E →+ F := ⟨⟨g, by have z := ag 0 0; simpa using z.symm⟩, ag⟩
  have same : f =ᶠ[𝓝 0] A := by
    filter_upwards [ball_mem_nhds (0:E) hr] with x hx
    have bx : ‖x‖ < r := by simpa [mem_ball] using hx
    have stay n : ‖shrink n x‖ < r := by
      dsimp [shrink]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg x)
        (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt bx
    have eq n : expand n x = f x := by
      induction n with
      | zero => simp [expand, shrink]
      | succ n ih => exact (step _ _ (stay _)).trans ih
    obtain ⟨n, e⟩ := (hg x).exists; exact (eq n).symm.trans e
  exact ⟨A.toRealLinearMap (continuous_of_continuousAt_zero A (by
    rw [ContinuousAt, map_zero]; exact cont.congr' same)), same⟩

private lemma germ_suffices (f : E → F) (L : E →L[ℝ] F) (eq : f =ᶠ[𝓝 0] L)
    (u : ℕ → E) {x : E} (lim : Tendsto (pref u) atTop (𝓝 x)) :
    ∃ y, Tendsto (pref (f ∘ u)) atTop (𝓝 y) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((steps_zero lim).eventually eq)
  let c := pref (f ∘ u) N - L (pref u N)
  have tail n (hn : N ≤ n) : pref (f ∘ u) n = L (pref u n) + c := by
    induction n, hn using Nat.le_induction with
    | base => dsimp [c]; abel
    | succ n hn ih =>
      simp only [pref, sum_range_succ, map_add, comp_apply] at ih ⊢; rw [ih, hN n hn]; abel
  exact ⟨L x + c, ((L.continuous.continuousAt.tendsto.comp lim).add_const c).congr'
    (eventually_atTop.mpr ⟨N, fun n hn ↦ (tail n hn).symm⟩)⟩

/-- **Termwise preservation of convergent ordered series characterizes a linear germ.**
Let $E,F$ be real normed spaces and $f:E\to F$ any map. Applying $f$ term by term takes every
series with convergent ordinary partial sums to another such series exactly when $f$ agrees
with a continuous real-linear map on a neighborhood of zero. No absolute convergence,
completeness, or initial regularity of $f$ is required.

Source: proved here. -/
theorem convergence_iff (f : E → F) :
    (∀ u : ℕ → E, (∃ x, Tendsto (fun n ↦ ∑ i ∈ range n, u i) atTop (𝓝 x)) →
      ∃ y, Tendsto (fun n ↦ ∑ i ∈ range n, f (u i)) atTop (𝓝 y)) ↔
    ∃ L : E →L[ℝ] F, f =ᶠ[𝓝 0] L := by
  constructor
  · intro h; obtain ⟨c, r, hr, a⟩ := local_data f (fun u hu ↦ h u ⟨0, hu⟩)
    exact extend_germ f c hr a
  · rintro ⟨L, eq⟩ u ⟨x, hx⟩; exact germ_suffices f L eq u hx

private lemma cut_limit {G : Type*} [NormedAddCommGroup G] (u : ℕ → G) (m : ℕ) :
    Tendsto (pref fun i ↦ if i < m then u i else 0) atTop (𝓝 (pref u m)) := by
  apply tendsto_const_nhds.congr'; filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  change pref u m = ∑ i ∈ range (m+k), (if i < m then u i else 0)
  rw [sum_range_add]
  have same : (∑ i ∈ range m, if i < m then u i else 0) = pref u m :=
    sum_congr rfl fun i hi ↦ ite_eq_left (mem_range.mp hi)
  simp [same]

/-- **Preservation of zero totals characterizes globally linear substitutions.**
For a map between real normed spaces, suppose every sequence whose ordinary partial sums tend
to zero still has partial sums tending to zero after the map is applied to its terms. This
holds exactly for continuous real-linear maps on the whole domain. In contrast to merely
retaining convergence, there is no freedom to change the map away from the origin.

Source: proved here. -/
theorem zero_total_iff (f : E → F) :
    (∀ u : ℕ → E, Tendsto (fun n ↦ ∑ i ∈ range n, u i) atTop (𝓝 0) →
      Tendsto (fun n ↦ ∑ i ∈ range n, f (u i)) atTop (𝓝 0)) ↔
    ∃ L : E →L[ℝ] F, ∀ x, f x = L x := by
  constructor
  · intro h
    obtain ⟨cont, r, hr, loc⟩ := local_data f (fun u hu ↦ ⟨0, h u hu⟩)
    have zero : f 0 = 0 := by
      have H := loc 0 0 (by simpa using hr) (by simpa using hr); simpa using H.symm
    have finite (u : ℕ → E) (n : ℕ) (hu : pref u n = 0) : pref (f ∘ u) n = 0 := by
      have H := h (fun i ↦ if i < n then u i else 0) (hu ▸ cut_limit u n)
      have eq i : f (if i < n then u i else 0) = (if i < n then f (u i) else 0) := by
        by_cases hi : i < n <;> simp [hi, zero]
      simp only [eq] at H; exact tendsto_nhds_unique (cut_limit (f ∘ u) n) H
    have tri (x y : E) : f x + f y + f (-(x+y)) = 0 := by
      let u (i : ℕ) := if i = 0 then x else if i = 1 then y else -(x+y)
      have H := finite u 3 (by simp [u, pref, sum_range_succ])
      simpa [u, pref, sum_range_succ] using H
    have add x y : f (x+y) = f x + f y := by
      have H := tri (x+y) 0; simp only [add_zero, zero] at H
      exact add_right_cancel (H.trans (tri x y).symm)
    let A : E →+ F := ⟨⟨f, zero⟩, add⟩
    exact ⟨A.toRealLinearMap (continuous_of_continuousAt_zero A (by
      rw [ContinuousAt, map_zero]; exact cont)), fun _ ↦ rfl⟩
  · rintro ⟨L, eq⟩ u hu
    simpa only [eq, ← map_sum, map_zero, comp_def] using L.continuous.continuousAt.tendsto.comp hu

end MathlibExt.SeriesSubstitution
