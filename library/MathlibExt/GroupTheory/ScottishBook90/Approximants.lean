/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ScottishBook90.BracketLimit
public import MathlibExt.GroupTheory.ScottishBook90.RealGenerators
import Mathlib.Analysis.Real.Sqrt

/-!
# Approximating tangent vectors at a sequence of scales

In a real analytic Lie group, take positive scales tending to zero. Multiplication of
approximating chart points adds the rescaled limits, and commutation squares the scale.
We keep the scale variable throughout the induction that starts with powers of two generators.
-/

noncomputable section

open Filter Topology Metric Asymptotics LieAlgebra Set
open scoped Manifold

namespace LieGroup.IdentityChart

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

/-- Let `G` be a group charted over a real normed space `E`. For subgroups `H n` of `G`, real
scales `r n`, and `a : E`, `Approximates H r a` means that there are vectors `x n : E` such that
`point G (x n) ∈ H n` for all sufficiently large `n` and `(r n)⁻¹ • x n → a`.

The definition allows arbitrary real scales, with `0⁻¹ = 0`. If `r n` is positive and tends to
zero, then `x n → 0`, so eventually `x n` is the centered chart coordinate of `point G (x n)`.
For general scales, `point G` is defined on all of `E` but this chart identity can fail. -/
@[expose] public def Approximates (H : ℕ → Subgroup G) (r : ℕ → ℝ) (a : E) : Prop :=
  ∃ x : ℕ → E, (∀ᶠ n in atTop, point G (x n) ∈ H n) ∧
    Tendsto (fun n => (r n)⁻¹ • x n) atTop (𝓝 a)

variable {H : ℕ → Subgroup G} {r t : ℕ → ℝ} {a b : E}

/-- Let `G` be a group charted over a real normed space. For any subgroups `H n` of `G` and
any real scales `r n`, the constant sequence `x n = 0` witnesses `Approximates H r 0`. -/
public lemma Approximates.zero : Approximates H r (0 : E) :=
  ⟨fun _ => 0, by simp, by simp⟩

variable [LieGroup 𝓘(ℝ, E) ⊤ G]

private lemma product_mem {x y : ℕ → E} (hx : Tendsto x atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 0)) (hxH : ∀ᶠ n in atTop, point G (x n) ∈ H n)
    (hyH : ∀ᶠ n in atTop, point G (y n) ∈ H n) :
    ∀ᶠ n in atTop, point G (product G (x n, y n)) ∈ H n := by
  filter_upwards [hxH, hyH, (hx.prodMk_nhds hy).eventually (point_product E G)] with n hn hm he
  rw [he]
  exact (H n).mul_mem hn hm

private lemma quotient_mem {x y : ℕ → E} (hx : Tendsto x atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 0)) (hxH : ∀ᶠ n in atTop, point G (x n) ∈ H n)
    (hyH : ∀ᶠ n in atTop, point G (y n) ∈ H n) :
    ∀ᶠ n in atTop, point G (quotient G (x n, y n)) ∈ H n := by
  filter_upwards [hxH, hyH, (hx.prodMk_nhds hy).eventually (point_quotient E G)] with n hn hm he
  rw [he]
  exact (H n).mul_mem hn ((H n).inv_mem hm)

private lemma Approximates.add (ha : Approximates H r a) (hb : Approximates H r b)
    (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0)) : Approximates H r (a + b) := by
  obtain ⟨x, hxH, hx⟩ := ha
  obtain ⟨y, hyH, hy⟩ := hb
  exact ⟨_, product_mem (tendsto_of_scaled hr hr₀ hx) (tendsto_of_scaled hr hr₀ hy) hxH hyH,
    scaled_product G hr hr₀ hx hy⟩

private lemma Approximates.neg (ha : Approximates H r a)
    (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0)) : Approximates H r (-a) := by
  obtain ⟨x, hxH, hx⟩ := ha
  have hz : Tendsto (fun _ : ℕ => (0 : E)) atTop (𝓝 0) := tendsto_const_nhds
  have hx₀ := tendsto_of_scaled hr hr₀ hx
  refine ⟨_, quotient_mem hz hx₀ (by simp) hxH, scaled_quotient G hr hz hx₀ ?_⟩
  simpa using hx.neg

private lemma Approximates.comm (ha : Approximates H (fun n => √(r n)) a)
    (hb : Approximates H (fun n => √(r n)) b) (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto r atTop (𝓝 0)) : Approximates H r (mixed G a b - mixed G b a) := by
  have hs (n : ℕ) := Real.sqrt_pos_of_pos (hr n)
  have hs₀ : Tendsto (fun n => √(r n)) atTop (𝓝 0) := by simpa using hr₀.sqrt
  obtain ⟨x, hxH, hx⟩ := ha
  obtain ⟨y, hyH, hy⟩ := hb
  have hx₀ := tendsto_of_scaled hs hs₀ hx
  have hy₀ := tendsto_of_scaled hs hs₀ hy
  have hxy := tendsto_of_scaled hs hs₀ (scaled_product G hs hs₀ hx hy)
  have hyx := tendsto_of_scaled hs hs₀ (scaled_product G hs hs₀ hy hx)
  refine ⟨_, quotient_mem hxy hyx (product_mem hx₀ hy₀ hxH hyH) (product_mem hy₀ hx₀ hyH hxH), ?_⟩
  simpa only [Real.mul_self_sqrt (hr _).le] using scaled_commutator G hs hs₀ hx hy

variable (G) in
private def powers (x : E) : ℕ → E
  | 0 => 0
  | k + 1 => product G (powers x k, x)

private lemma powers_bound {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H : Subgroup G) (x : E), point G x ∈ H →
      ∀ k : ℕ, 2 * (k * ‖x‖) < δ → point G (powers G x k) ∈ H ∧
        ‖powers G x k - (k : ℝ) • x‖ ≤ ε * (k * ‖x‖) := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp
    (((product_increment E G).bound hε).and (point_product E G))
  refine ⟨δ, hδ, fun K x hx k => ?_⟩
  induction k with
  | zero => simp [powers]
  | succ k ih =>
    intro hk
    rw [Nat.cast_succ, add_mul, one_mul] at hk
    have hx₀ := norm_nonneg x
    have hk₀ : 0 ≤ (k : ℝ) * ‖x‖ := by positivity
    obtain ⟨hK, hbound⟩ := ih (by linarith)
    have hnorm := norm_le_norm_sub_add (powers G x k) ((k : ℝ) • x)
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hnorm
    have hnear : dist (powers G x k, x) (0 : E × E) < δ := by
      rw [dist_zero_right, Prod.norm_def, max_lt_iff]
      constructor <;> linarith [mul_le_mul_of_nonneg_right hε₁ hk₀]
    obtain ⟨hstep, hmul⟩ := h hnear
    rw [powers, hmul]
    refine ⟨K.mul_mem hK hx, ?_⟩
    rw [Nat.cast_succ, add_smul, one_smul, add_mul, one_mul, mul_add, add_comm (ε * _)]
    refine le_trans (le_of_eq (congrArg norm ?_))
      ((norm_add_le _ _).trans (add_le_add hstep hbound))
    dsimp
    abel

private lemma nonneg_multiple (ha : ∀ᶠ n in atTop, point G (t n • a) ∈ H n)
    (ht : ∀ n, 0 < t n) (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (htr : Tendsto (fun n => t n / r n) atTop (𝓝 0)) {d : ℝ} (hd : 0 ≤ d) :
    Approximates H r (d • a) := by
  let s n := t n / r n
  have hs (n) : 0 < s n := div_pos (ht n) (hr n)
  let k (n : ℕ) := ⌊d / s n⌋₊
  have hk (n) : (k n : ℝ) * s n ≤ d :=
    (le_div_iff₀ (hs n)).mp (Nat.floor_le (div_nonneg hd (hs n).le))
  have hlim : Tendsto (fun n => (k n : ℝ) * s n) atTop (𝓝 d) := by
    have hl : Tendsto (fun n => d - s n) atTop (𝓝 d) := by simpa using htr.const_sub d
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ hk
    intro n
    have h : d < ((k n : ℝ) + 1) * s n := (div_lt_iff₀ (hs n)).mp (Nat.lt_floor_add_one _)
    linarith
  let u n := t n • a
  let m n := (k n : ℝ) * ‖u n‖
  have hm (n) : m n ≤ (d * ‖a‖) * r n := by
    have h := mul_le_mul_of_nonneg_right (hk n) (norm_nonneg a)
    calc
      m n = ((k n : ℝ) * s n * ‖a‖) * r n := by
        dsimp [m, u, s]
        rw [norm_smul, Real.norm_of_nonneg (ht n).le]
        have := (hr n).ne'
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h (hr n).le
  have hsmall (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, 2 * m n < δ := by
    have h : Tendsto (fun n => 2 * ((d * ‖a‖) * r n)) atTop (𝓝 0) := by
      simpa using (hr₀.const_mul (d * ‖a‖)).const_mul 2
    filter_upwards [h.eventually_lt_const hδ] with n hn
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hm n) (by norm_num)) hn
  let x n := powers G (u n) (k n)
  have hstep {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) : ∀ᶠ n in atTop,
      point G (x n) ∈ H n ∧ ‖x n - (k n : ℝ) • u n‖ ≤ ε * m n := by
    obtain ⟨δ, hδ, h⟩ := powers_bound (G := G) (E := E) hε hε₁
    filter_upwards [ha, hsmall δ hδ] with n hn hm'
    exact h (H n) (u n) hn (k n) hm'
  refine ⟨x, (hstep zero_lt_one le_rfl).mono fun _ h => h.1, ?_⟩
  have he : (fun n => x n - (k n : ℝ) • u n) =o[atTop] m := by
    rw [isLittleO_iff]
    intro ε hε
    filter_upwards [hstep (lt_min hε zero_lt_one) (min_le_right _ _)] with n hn
    exact hn.2.trans (mul_le_mul (min_le_left _ _) (le_abs_self _) (by unfold m; positivity) hε.le)
  have hb : m =O[atTop] r := by
    refine IsBigO.of_bound (d * ‖a‖) (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (hr n).le, Real.norm_of_nonneg (show 0 ≤ m n by unfold m; positivity)]
    exact hm n
  have hc : Tendsto (fun n => (r n)⁻¹ • (k n : ℝ) • u n) atTop (𝓝 (d • a)) := by
    refine (hlim.smul_const a).congr' (Eventually.of_forall fun n => ?_)
    dsimp [s, u]
    rw [smul_smul, smul_smul]
    congr 1
    rw [div_eq_mul_inv]
    ring
  simpa only [smul_sub, sub_add_cancel, zero_add] using
    (he.trans_isBigO hb).tendsto_inv_smul_nhds_zero.add hc

/-- Let `H n` be subgroups of a real analytic Lie group `G` modeled on a real normed space `E`.
Suppose `t n` and `r n` are positive for every `n`, with `r n → 0` and `t n / r n → 0`. If
`a : E` satisfies `point G (t n • a) ∈ H n` for all sufficiently large `n`, then for every
real `d` there are vectors `x n : E` with `point G (x n) ∈ H n` eventually and
`(r n)⁻¹ • x n → d • a`. -/
public lemma approximates_multiple (ha : ∀ᶠ n in atTop, point G (t n • a) ∈ H n)
    (ht : ∀ n, 0 < t n) (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (htr : Tendsto (fun n => t n / r n) atTop (𝓝 0)) (d : ℝ) :
    Approximates H r (d • a) := by
  rcases le_total 0 d with h | h
  · exact nonneg_multiple ha ht hr hr₀ htr h
  · simpa using (nonneg_multiple ha ht hr hr₀ htr (neg_nonneg.mpr h)).neg hr hr₀

variable (E G) in
/-- Tangent coordinates at the identity in the preferred chart. The tangent space in
this chart is a type synonym of the model space. -/
@[expose] public def tangentCoord : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ[ℝ] E :=
  LinearEquiv.refl ℝ E

local notation "𝔤" => GroupLieAlgebra 𝓘(ℝ, E) G

private lemma approx_lie {u v : 𝔤} (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (hu : Approximates H (fun n => √(r n)) (tangentCoord E G u))
    (hv : Approximates H (fun n => √(r n)) (tangentCoord E G v)) :
    Approximates H r (tangentCoord E G ⁅u, v⁆) := by
  rw [bracket_eq_mixed]
  exact hu.comm hv hr hr₀

variable [CompleteSpace E] {u v : GroupLieAlgebra 𝓘(ℝ, E) G}

private lemma approx_span (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (h : Submodule.span ℝ (range (adBracketFamily u v)) = (⊤ : Submodule ℝ 𝔤))
    (hw : ∀ i, ∀ d : ℝ, Approximates H r (tangentCoord E G (d • adBracketFamily u v i)))
    (z : E) : Approximates H r z := by
  obtain ⟨w, rfl⟩ := (tangentCoord E G).surjective z
  have hm : w ∈ Submodule.span ℝ (range (adBracketFamily u v)) := by rw [h]; trivial
  suffices ∀ d : ℝ, Approximates H r (tangentCoord E G (d • w)) by simpa using this 1
  induction hm using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hw i
  | zero => intro d; simpa using (Approximates.zero (H := H) (r := r) (E := E))
  | add _ _ _ _ ha hb =>
    intro d
    rw [smul_add, map_add]
    exact (ha d).add (hb d) hr hr₀
  | smul t _ _ ha => intro d; rw [smul_smul]; exact ha _

/-- Let `H n` be subgroups of a real analytic Lie group `G` modeled on a real Banach space `E`.
Suppose the positive iterates of `ad u` applied to `v` and their pairwise brackets span the
Lie algebra of `G` over the reals. Let `r n` be positive for every `n`, with `r n → 0`.
If `Approximates H (fun n => √(r n)) w` holds for every `w : E`, then for each `z : E` there
is a sequence `x n : E` with `point G (x n) ∈ H n` eventually and `(r n)⁻¹ • x n → z`. -/
public lemma approximates_of_sqrt (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (h : Submodule.span ℝ (range (adBracketFamily u v)) = (⊤ : Submodule ℝ 𝔤))
    (hs : ∀ w : E, Approximates H (fun n => √(r n)) w) (z : E) : Approximates H r z := by
  refine approx_span hr hr₀ h ?_ z
  rintro (n | ⟨i, j⟩) d
  · cases n <;> rw [adBracketFamily, adBrackets, ← smul_lie] <;>
      exact approx_lie hr hr₀ (hs _) (hs _)
  · rw [adBracketFamily, ← smul_lie]
    exact approx_lie hr hr₀ (hs _) (hs _)

/-- Let `G` be a real analytic Lie group modeled on a real Banach space `E`. Suppose that for
two tangent vectors `u` and `v` at the identity, the positive iterates of `ad u` applied to `v`
and their pairwise brackets span the Lie algebra of `G` over the reals. Let `t n` be positive
for every `n`. Suppose that for all sufficiently large `n` the subgroup `H n` of `G` contains
both `point G (t n • tangentCoord E G u)` and `point G (t n • tangentCoord E G v)`.

For each positive sequence `r` with `r n → 0` and `t n / r n → 0` and each `z : E`, there is
a sequence `x n : E` with `point G (x n) ∈ H n` eventually and `(r n)⁻¹ • x n → z`. -/
public lemma approximates_of_generators (ht : ∀ n, 0 < t n)
    (hu : ∀ᶠ n in atTop, point G (t n • tangentCoord E G u) ∈ H n)
    (hv : ∀ᶠ n in atTop, point G (t n • tangentCoord E G v) ∈ H n)
    (h : Submodule.span ℝ (range (adBracketFamily u v)) = (⊤ : Submodule ℝ 𝔤))
    (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (htr : Tendsto (fun n => t n / r n) atTop (𝓝 0)) (z : E) : Approximates H r z := by
  let P (w : 𝔤) := ∀ (s : ℕ → ℝ), (∀ n, 0 < s n) → Tendsto s atTop (𝓝 0) →
    Tendsto (fun n => t n / s n) atTop (𝓝 0) → ∀ d : ℝ,
      Approximates H s (tangentCoord E G (d • w))
  have gen (w : 𝔤) (hw : ∀ᶠ n in atTop, point G (t n • tangentCoord E G w) ∈ H n) : P w := by
    intro s hs hs₀ hts d
    rw [map_smul]
    exact approximates_multiple hw ht hs hs₀ hts d
  have step (x y : 𝔤) (hx : P x) (hy : P y) : P ⁅x, y⁆ := by
    intro s hs hs₀ hts d
    have hq (n) := Real.sqrt_pos_of_pos (hs n)
    have hq₀ : Tendsto (fun n => √(s n)) atTop (𝓝 0) := by simpa using hs₀.sqrt
    have htq : Tendsto (fun n => t n / √(s n)) atTop (𝓝 0) := by
      have hlim := hts.mul hq₀
      rw [zero_mul] at hlim
      refine hlim.congr' (Eventually.of_forall fun n => ?_)
      rw [div_mul_eq_mul_div, div_eq_div_iff (hs n).ne' (hq n).ne', mul_assoc,
        Real.mul_self_sqrt (hs n).le]
    rw [← smul_lie]
    exact approx_lie hs hs₀ (hx _ hq hq₀ htq d) (by simpa using hy _ hq hq₀ htq 1)
  have hi (i : ℕ) : P (adBrackets u v i) := by
    induction i with
    | zero => exact step u v (gen _ hu) (gen _ hv)
    | succ i ih => exact step u _ (gen _ hu) ih
  refine approx_span hr hr₀ h ?_ z
  rintro (i | ⟨i, j⟩)
  · exact hi i r hr hr₀ htr
  · exact step _ _ (hi i) (hi j) r hr hr₀ htr

end LieGroup.IdentityChart
