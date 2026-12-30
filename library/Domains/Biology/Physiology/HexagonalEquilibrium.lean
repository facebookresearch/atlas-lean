/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.HexagonalMeshCertificate

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Static equilibrium of the prestressed mesh

In each sector the two oblique anchors pull along fixed directions. The intervening
three springs have zero rest length, so their vector forces are differences of
endpoint positions. Only the wall tension requires solving a nonlinear equation.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Biology.HexagonalSpringNetworkWanted.Mesh

/-- Vector subtracted from the initial position per unit contraction parameter. -/
def speed (v : Fin 54) : Plane :=
  let i := sector v
  match v.val / 6 with
  | 0 => (34 : ℝ) • axis i
  | 1 => (16 : ℝ) • axis i
  | 2 => (6 : ℝ) • axis i + (2 : ℝ) • axis (next i)
  | 3 => (2 : ℝ) • axis i + (6 : ℝ) • axis (next i)
  | _ => 0

/-- The configuration at contraction parameter `t`. -/
def pos (t : ℝ) (v : Fin 54) : Plane := start v - t • speed v

/-- The signed radial factor, equal to the wall radius for `0 ≤ t ≤ 1/100`. -/
def radius (t : ℝ) := 6 - 34 * t

/-- The wall's nonlinear coefficient in the active force law. -/
def coeff (nl : Bool) : ℝ := if nl then 1 else 0

/-- Wall tension, in terms of the positive extension `h`. -/
def tension (nl : Bool) (h : ℝ) := 26 * h + coeff nl * h ^ 2

/-- Equilibrated wall extension. -/
def balanced (nl : Bool) (t h : ℝ) : Prop :=
  0 < h ∧ h < radius t ∧ tension nl h = 26 + 18 * t

/-- The three middle-ring springs in each sector have zero rest length. Each oblique
anchor is prestressed in proportion to the length of its direction vector. -/
def rest (t h : ℝ) (e : Fin 72) : ℝ :=
  let a := (ends e).1
  let b := (ends e).2
  match e.val / 6 with
  | 0 => radius t - h
  | 1 => 4
  | 5 | 6 => dist (start a) (start b) - 3 * ‖speed a‖
  | _ => 0

/-- Signed spring tension, including the zero of extension. -/
def law (nl : Bool) (e : Fin 72) (x : ℝ) : ℝ :=
  if e.val < 6 then 26 * x + coeff nl * (x * |x|) else x

/-- The axial force on the first endpoint for parameter `t` and wall extension `h`. -/
def pull (nl : Bool) (t h : ℝ) (e : Fin 72) : Plane :=
  let d := pos t (ends e).2 - pos t (ends e).1
  (law nl e (‖d‖ - rest t h e) / ‖d‖) • d

open Filter Topology

private lemma sector_node (k : Fin 9) (i : Fin 6) : sector (node k i) = i := by
  revert k i
  decide +kernel

private lemma kind_node (k : Fin 9) (i : Fin 6) : (node k i).val / 6 = k.val := by
  revert k i
  decide +kernel

private lemma sector_edge (k : Fin 12) (i : Fin 6) : sector (edge k i) = i := by
  revert k i
  decide +kernel

private lemma kind_edge (k : Fin 12) (i : Fin 6) : (edge k i).val / 6 = k.val := by
  revert k i
  decide +kernel

/-- At parameter zero the configuration agrees with the initial mesh. -/
@[simp] theorem pos_zero : pos 0 = start := by ext; simp [pos]

/-- At parameter `t`, wall vertex `i` has position `(6 - 34 * t) • axis i`. -/
theorem pos_wall (t : ℝ) (i : Fin 6) : pos t (node 0 i) = radius t • axis i := by
  unfold pos speed
  rw [kind_node, sector_node, start_wall]
  change (6 : ℝ) • axis i - t • (34 : ℝ) • axis i = _
  rw [smul_smul, ← sub_smul]
  unfold radius
  rw [mul_comm t]

/-- A node on the outer boundary stays at its initial position for every parameter `t`. -/
theorem fixed (v : Fin 54) (hv : outer v) (t : ℝ) : pos t v = start v := by
  have h := (outer_iff v).mp hv
  have he : speed v = 0 := by
    unfold speed
    split <;> first | rfl | omega
  simp [pos, he]

/-- For any `δ > 0`, some `0 < t ≤ 1 / 100` satisfies `52 * t ≤ δ` and gives distinct positions to
distinct nodes. -/
theorem exists_step {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 100 ∧ 52 * t ≤ δ ∧ Function.Injective (pos t) := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ v w, v ≠ w → pos t v ≠ pos t w := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun w => ?_
    by_cases hv : v = w
    · exact Eventually.of_forall fun _ hn => (hn hv).elim
    have hc : Continuous (fun t => pos t v - pos t w) := by unfold pos; fun_prop
    have hn : pos 0 v - pos 0 w ≠ 0 := sub_ne_zero.mpr (by rw [pos_zero]; exact start_inj.ne hv)
    filter_upwards [hc.continuousAt.eventually_ne hn] with t ht _ using sub_ne_zero.mp ht
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 / 100 ∧ 52 * t ≤ δ ∧ Function.Injective (pos t) := by
    filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds,
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100) : Set.Iio (1 / 100 : ℝ) ∈ 𝓝 0) |>
        mem_nhdsWithin_of_mem_nhds,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < δ / 52 by positivity))]
      with t ht hinj ht' hδ'
    exact ⟨ht, le_of_lt ht', by change t < δ / 52 at hδ'; linarith,
      fun v w he => by_contra fun hn => hinj v w hn he⟩
  exact hh.exists

/-- For either force law and `0 < t ≤ 1 / 100`, there are balanced wall extensions `h` at zero and
`h'` at `t` with `h < h' ≤ h + 18 * t`. -/
theorem wall_solution (nl : Bool) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 100) :
    ∃ h h', balanced nl 0 h ∧ balanced nl t h' ∧ h < h' ∧ h' ≤ h + 18 * t := by
  have hd : 0 ≤ coeff nl := by cases nl <;> norm_num [coeff]
  have solve (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1 / 100) : ∃ u, balanced nl s u := by
    have hc : Continuous (tension nl) := by unfold tension; fun_prop
    have hm : 26 + 18 * s ∈ Set.Icc (tension nl 0) (tension nl 5) := by
      constructor <;> unfold tension <;> linarith
    obtain ⟨u, ⟨hu, hu'⟩, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 5)
      hc.continuousOn hm
    refine ⟨u, hu.lt_of_ne ?_, by unfold radius; linarith, he⟩
    rintro rfl
    unfold tension at he
    linarith
  obtain ⟨u, hu⟩ := solve 0 le_rfl (by norm_num)
  obtain ⟨v, hv⟩ := solve t ht.le ht'
  have h₀ := hu.2.2
  have h₁ := hv.2.2
  unfold tension at h₀ h₁
  have hh : (v - u) * (26 + coeff nl * (v + u)) = 18 * t := by linarith
  have hs := mul_nonneg hd (add_nonneg hv.1.le hu.1.le)
  have hl : u < v := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (show 0 ≤ 26 + coeff nl * (v + u) by linarith)]
  exact ⟨u, v, hu, hv, hl, by linarith [mul_nonneg (sub_nonneg.mpr hl.le) hs]⟩

private lemma signed_square (x : ℝ) : HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · convert (hasDerivAt_id' x).mul (hasDerivAt_abs_neg hx) using 1
    rw [abs_of_neg hx]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    apply Filter.Tendsto.congr' (f₁ := fun y : ℝ => |y|)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp [smul_eq_mul, show y ≠ 0 from hy]
    simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · convert (hasDerivAt_id' x).mul (hasDerivAt_abs_pos hx) using 1
    rw [abs_of_pos hx]
    ring

/-- At extension `x`, the force derivative is `26 + 2 * coeff nl * |x|` for spring indices below
six and `1` for all other springs. -/
theorem law_deriv (nl : Bool) (e : Fin 72) (x : ℝ) : HasDerivAt (law nl e)
    (if e.val < 6 then 26 + 2 * coeff nl * |x| else 1) x := by
  unfold law
  by_cases h : e.val < 6
  · simp only [h, ↓reduceIte]
    convert ((hasDerivAt_id' x).const_mul 26).add ((signed_square x).const_mul (coeff nl))
      using 1
    ring
  simpa [h] using hasDerivAt_id' x

private lemma wall_dir (i : Fin 6) : axis (next i) - axis i = axis (next (next i)) := by
  rw [sub_eq_iff_eq_add', axis_rec]

private lemma spoke_dir (t : ℝ) (i : Fin 6) :
    pos t (node 1 i) - pos t (node 0 i) = (30 + 18 * t) • axis i := by
  rw [pos_wall, pos, start_inner]
  unfold speed radius
  rw [kind_node, sector_node]
  change (36 : ℝ) • axis i - t • (16 : ℝ) • axis i - _ = _
  module

private lemma anchor_ray (e : Fin 72) (he : e.val / 6 = 5 ∨ e.val / 6 = 6) :
    outer (ends e).2 ∧ ∃ l : ℝ, 3 < l ∧
      start (ends e).2 - start (ends e).1 = l • speed (ends e).1 := by
  constructor
  · rw [outer_iff]
    revert e
    decide +kernel
  rcases he with he | he
  · simp only [ends, he]
    change ∃ l : ℝ, 3 < l ∧ start (node 4 (sector e)) - start (node 2 (sector e)) =
      l • speed (node 2 (sector e))
    unfold speed
    rw [kind_node, sector_node]
    exact anchor true (sector e)
  simp only [ends, he]
  change ∃ l : ℝ, 3 < l ∧ start (node 7 (sector e)) - start (node 3 (sector e)) =
    l • speed (node 3 (sector e))
  unfold speed
  rw [kind_node, sector_node]
  exact anchor false (sector e)

private lemma rest_anchor (t h : ℝ) (e : Fin 72) (he : e.val / 6 = 5 ∨ e.val / 6 = 6) :
    rest t h e = dist (start (ends e).1) (start (ends e).2) - 3 * ‖speed (ends e).1‖ := by
  unfold rest
  rcases he with he | he <;> rw [he] <;> rfl

private lemma rest_middle (t h : ℝ) (e : Fin 72) (hk : 2 ≤ e.val / 6)
    (he : ¬(e.val / 6 = 5 ∨ e.val / 6 = 6)) : rest t h e = 0 := by
  unfold rest
  split <;> first | rfl | omega

/-- If the wall extension is balanced at zero, each initial rest length is nonnegative and
strictly less than the initial distance between its endpoints. -/
theorem prestress {nl : Bool} {h : ℝ} (hh : balanced nl 0 h) (e : Fin 72) :
    0 ≤ rest 0 h e ∧ rest 0 h e < dist (start (ends e).1) (start (ends e).2) := by
  have hd := dist_pos.mpr (start_inj.ne (no_loop e))
  by_cases hw : e.val / 6 = 0
  · have h₀ := hh.1
    have h₁ := hh.2.1
    have he : ‖start (node 0 (next (sector e))) - start (node 0 (sector e))‖ = 6 := by
      rw [start_wall, start_wall, ← smul_sub, wall_dir, norm_smul, norm_axis, Real.norm_eq_abs]
      norm_num
    rw [dist_comm, dist_eq_norm]
    simp only [rest, ends, hw]
    change 0 ≤ radius 0 - h ∧ radius 0 - h < _
    rw [he]
    unfold radius at *
    constructor <;> linarith
  by_cases hr : e.val / 6 = 1
  · have he := spoke_dir 0 (sector e)
    rw [pos_zero] at he
    rw [dist_comm, dist_eq_norm]
    simp only [rest, ends, hr]
    rw [he, norm_smul, norm_axis, Real.norm_eq_abs]
    norm_num
  by_cases ha : e.val / 6 = 5 ∨ e.val / 6 = 6
  · obtain ⟨_, l, hl, he⟩ := anchor_ray e ha
    rw [rest_anchor _ _ _ ha]
    rw [dist_comm, dist_eq_norm, he, norm_smul, Real.norm_eq_abs,
      abs_of_pos (show 0 < l by linarith)] at hd ⊢
    have hs : 0 < ‖speed (ends e).1‖ := pos_of_mul_pos_right hd (by linarith)
    constructor <;> nlinarith
  rw [rest_middle _ _ e (by omega) ha]
  exact ⟨le_rfl, hd⟩

/-- Suppose `t > 0`, `52 * t ≤ δ`, and the extensions `h` at zero and `h'` at `t` are balanced for
the same law with `h < h' ≤ h + 18 * t`. All new rest lengths are nonnegative. Those of the first
six springs decrease by a positive amount at most `δ`, and the others stay unchanged. -/
theorem shorten {nl : Bool} {t h h' δ : ℝ} (ht : 0 < t) (hd : 52 * t ≤ δ)
    (h₀ : balanced nl 0 h) (h₁ : balanced nl t h') (hlo : h < h') (hhi : h' ≤ h + 18 * t)
    (e : Fin 72) : 0 ≤ rest t h' e ∧
    (e.val < 6 → 0 < rest 0 h e - rest t h' e ∧ rest 0 h e - rest t h' e ≤ δ) ∧
    (¬ e.val < 6 → rest t h' e = rest 0 h e) := by
  by_cases hw : e.val < 6
  · have he := h₁.2.1
    simp only [rest, Nat.div_eq_of_lt hw, hw, not_true_eq_false, false_implies,
      true_implies, and_true]
    unfold radius at *
    exact ⟨by linarith, by linarith, by linarith⟩
  have he : rest t h' e = rest 0 h e := by
    unfold rest
    split <;> first | rfl | omega
  exact ⟨he.symm ▸ (prestress h₀ e).1, fun h => (hw h).elim, fun _ => he⟩

private lemma pull_wall {nl : Bool} {t h : ℝ} (hh : balanced nl t h) (i : Fin 6) :
    pull nl t h (edge 0 i) = (26 + 18 * t) • axis (next (next i)) := by
  have hr := hh.1.trans hh.2.1
  have hw : (edge 0 i).val < 6 := by simp [edge]
  have he : ends (edge 0 i) = (node 0 i, node 0 (next i)) := by revert i; decide +kernel
  have hl : rest t h (edge 0 i) = radius t - h := by unfold rest; rw [kind_edge]; rfl
  have hn : ‖radius t • axis (next (next i))‖ = radius t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_axis, mul_one]
  unfold pull
  simp only [he, pos_wall, ← smul_sub, wall_dir, hn, hl, sub_sub_cancel, law, hw,
    ↓reduceIte, abs_of_pos hh.1, ← sq, smul_smul, div_mul_cancel₀ _ hr.ne']
  rw [← hh.2.2]
  rfl

private lemma pull_spoke {t : ℝ} (ht : 0 ≤ t) (nl : Bool) (h : ℝ) (i : Fin 6) :
    pull nl t h (edge 1 i) = (26 + 18 * t) • axis i := by
  have hr : 0 < 30 + 18 * t := by linarith
  have hw : ¬ (edge 1 i).val < 6 := by simp [edge]
  have he : ends (edge 1 i) = (node 0 i, node 1 i) := by revert i; decide +kernel
  have hl : rest t h (edge 1 i) = 4 := by unfold rest; rw [kind_edge]; rfl
  unfold pull
  simp only [he, spoke_dir, norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_axis, mul_one,
    hl, law, hw, ↓reduceIte, smul_smul, div_mul_cancel₀ _ hr.ne']
  congr 1
  ring

private lemma pull_middle (nl : Bool) (t h : ℝ) (e : Fin 72)
    (hlo : 2 ≤ e.val / 6) (hhi : e.val / 6 ≤ 4) :
    pull nl t h e = pos t (ends e).2 - pos t (ends e).1 := by
  have hw : ¬ e.val < 6 := by omega
  unfold pull
  simp only [law, hw, ↓reduceIte, rest_middle t h e hlo (by omega), sub_zero]
  by_cases he : pos t (ends e).2 - pos t (ends e).1 = 0
  · simp [he]
  rw [div_self (norm_ne_zero_iff.mpr he), one_smul]

private lemma pull_anchor {t : ℝ} (ht : 0 ≤ t) (nl : Bool) (h : ℝ)
    (e : Fin 72) (he : e.val / 6 = 5 ∨ e.val / 6 = 6) :
    pull nl t h e = (3 + t) • speed (ends e).1 := by
  obtain ⟨ho, l, hl, heq⟩ := anchor_ray e he
  have hd : pos t (ends e).2 - pos t (ends e).1 = (l + t) • speed (ends e).1 := by
    rw [fixed _ ho, pos, sub_sub_eq_add_sub, add_comm, add_sub_assoc, heq, add_comm, add_smul]
  have h₁ : 0 < l := by linarith
  have h₂ : 0 < l + t := by linarith
  have hw : ¬ e.val < 6 := by omega
  unfold pull
  simp only [law, hw, ↓reduceIte, hd, rest_anchor _ _ _ he, norm_smul, Real.norm_eq_abs,
    abs_of_pos h₂]
  rw [dist_comm, dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_pos h₁, smul_smul]
  by_cases hz : speed (ends e).1 = 0
  · simp [hz]
  have hn := norm_ne_zero_iff.mpr hz
  congr 1
  field_simp
  ring

private def forceAt (F : Fin 72 → Plane) (v : Fin 54) (e : Fin 72) :=
  if (ends e).1 = v then F e else if (ends e).2 = v then -F e else 0

private lemma sum_three {a b c : Fin 72} {v : Fin 54} (F : Fin 72 → Plane) (hv : ¬outer v)
    (ha : (ends a).1 = v) (hb : (ends b).1 = v ∨ (ends b).2 = v) (hc : (ends c).2 = v)
    (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∑ e, forceAt F v e = F a + forceAt F v b - F c := by
  let s := Finset.univ.filter (fun e => (ends e).1 = v ∨ (ends e).2 = v)
  have hs : ({a, b, c} : Finset (Fin 72)) = s := by
    apply Finset.eq_of_subset_of_card_le
    · simp only [s, Finset.insert_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.singleton_subset_iff]
      exact ⟨Or.inl ha, hb, Or.inr hc⟩
    · have hcard : s.card = 3 := trivalent v hv
      rw [hcard]
      simp [hd.1, hd.2.1, hd.2.2]
  have hsum : (∑ e ∈ s, forceAt F v e) = ∑ e, forceAt F v e := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    simp [s] at he
    simp [forceAt, he.1, he.2]
  have hne : (ends c).1 ≠ v := hc ▸ no_loop c
  rw [← hsum, ← hs, Finset.sum_insert (by simp [hd.1, hd.2.1]), Finset.sum_pair hd.2.2]
  simp only [forceAt, ha, hne, hc, ↓reduceIte, sub_eq_add_neg, add_assoc]

private lemma wall_net (F : Fin 72 → Plane) (i : Fin 6) :
    ∑ e, forceAt F (node 0 (next i)) e =
      F (edge 0 (next i)) + F (edge 1 (next i)) - F (edge 0 i) := by
  have he : ∀ i, (ends (edge 0 (next i))).1 = node 0 (next i) ∧
      (ends (edge 1 (next i))).1 = node 0 (next i) ∧ (ends (edge 0 i)).2 = node 0 (next i) ∧
      edge 0 (next i) ≠ edge 1 (next i) ∧ edge 0 (next i) ≠ edge 0 i ∧
        edge 1 (next i) ≠ edge 0 i := by decide +kernel
  obtain ⟨ha, hb, hc, hd⟩ := he i
  rw [sum_three F (by rw [outer_iff]; simp [node]; omega) ha (Or.inl hb) hc hd]
  simp [forceAt, hb]

private lemma inner_net (F : Fin 72 → Plane) (i : Fin 6) :
    ∑ e, forceAt F (node 1 (next i)) e =
      F (edge 2 (next i)) - F (edge 1 (next i)) - F (edge 4 i) := by
  have he : ∀ i, (ends (edge 2 (next i))).1 = node 1 (next i) ∧
      (ends (edge 1 (next i))).2 = node 1 (next i) ∧ (ends (edge 4 i)).2 = node 1 (next i) ∧
      edge 2 (next i) ≠ edge 1 (next i) ∧ edge 2 (next i) ≠ edge 4 i ∧
        edge 1 (next i) ≠ edge 4 i := by decide +kernel
  obtain ⟨ha, hb, hc, hd⟩ := he i
  have hn : (ends (edge 1 (next i))).1 ≠ node 1 (next i) := hb ▸ no_loop _
  rw [sum_three F (by rw [outer_iff]; simp [node]; omega) ha (Or.inr hb) hc hd]
  simp [forceAt, hb, hn, sub_eq_add_neg]

private lemma left_net (F : Fin 72 → Plane) (i : Fin 6) :
    ∑ e, forceAt F (node 2 i) e = F (edge 3 i) + F (edge 5 i) - F (edge 2 i) := by
  have he : ∀ i, (ends (edge 3 i)).1 = node 2 i ∧ (ends (edge 5 i)).1 = node 2 i ∧
      (ends (edge 2 i)).2 = node 2 i ∧ edge 3 i ≠ edge 5 i ∧ edge 3 i ≠ edge 2 i ∧
      edge 5 i ≠ edge 2 i := by decide +kernel
  obtain ⟨ha, hb, hc, hd⟩ := he i
  rw [sum_three F (by rw [outer_iff]; simp [node]; omega) ha (Or.inl hb) hc hd]
  simp [forceAt, hb]

private lemma right_net (F : Fin 72 → Plane) (i : Fin 6) :
    ∑ e, forceAt F (node 3 i) e = F (edge 4 i) + F (edge 6 i) - F (edge 3 i) := by
  have he : ∀ i, (ends (edge 4 i)).1 = node 3 i ∧ (ends (edge 6 i)).1 = node 3 i ∧
      (ends (edge 3 i)).2 = node 3 i ∧ edge 4 i ≠ edge 6 i ∧ edge 4 i ≠ edge 3 i ∧
      edge 6 i ≠ edge 3 i := by decide +kernel
  obtain ⟨ha, hb, hc, hd⟩ := he i
  rw [sum_three F (by rw [outer_iff]; simp [node]; omega) ha (Or.inl hb) hc hd]
  simp [forceAt, hb]

/-- For `t ≥ 0` and a balanced wall extension at `t`, the signed spring forces sum to zero at
every node off the outer boundary. -/
theorem equilibrium {nl : Bool} {t h : ℝ} (ht : 0 ≤ t) (hh : balanced nl t h)
    (v : Fin 54) (hv : ¬ outer v) :
    (∑ e : Fin 72, if (ends e).1 = v then pull nl t h e
      else if (ends e).2 = v then -pull nl t h e else 0) = 0 := by
  have kinds : ∀ v : Fin 54, v.val < 24 → ∃ i,
      v = node 0 (next i) ∨ v = node 1 (next i) ∨ v = node 2 i ∨ v = node 3 i := by
    decide +kernel
  have h₂ (i : Fin 6) : pull nl t h (edge 2 i) = pos t (node 2 i) - pos t (node 1 i) := by
    rw [pull_middle _ _ _ _ (by rw [kind_edge]; decide) (by rw [kind_edge]; decide)]
    unfold ends
    rw [kind_edge, sector_edge]
    rfl
  have h₃ (i : Fin 6) : pull nl t h (edge 3 i) = pos t (node 3 i) - pos t (node 2 i) := by
    rw [pull_middle _ _ _ _ (by rw [kind_edge]; decide) (by rw [kind_edge]; decide)]
    unfold ends
    rw [kind_edge, sector_edge]
    rfl
  have h₄ (i : Fin 6) : pull nl t h (edge 4 i) = pos t (node 1 (next i)) - pos t (node 3 i) := by
    rw [pull_middle _ _ _ _ (by rw [kind_edge]; decide) (by rw [kind_edge]; decide)]
    unfold ends
    rw [kind_edge, sector_edge]
    rfl
  have h₅ (i : Fin 6) : pull nl t h (edge 5 i) = (3 + t) • speed (node 2 i) := by
    rw [pull_anchor ht _ _ _ (by rw [kind_edge]; decide)]
    unfold ends
    rw [kind_edge, sector_edge]
    rfl
  have h₆ (i : Fin 6) : pull nl t h (edge 6 i) = (3 + t) • speed (node 3 i) := by
    rw [pull_anchor ht _ _ _ (by rw [kind_edge]; decide)]
    unfold ends
    rw [kind_edge, sector_edge]
    rfl
  have ha (i : Fin 6) : pos t (node 1 i) = (36 - 16 * t) • axis i := by
    rw [pos, start_inner]
    unfold speed
    rw [kind_node, sector_node]
    change (36 : ℝ) • axis i - t • (16 : ℝ) • axis i = _
    module
  have hb (i : Fin 6) : speed (node 2 i) = (6 : ℝ) • axis i + (2 : ℝ) • axis (next i) := by
    unfold speed
    rw [kind_node, sector_node]
    rfl
  have hc (i : Fin 6) : speed (node 3 i) = (2 : ℝ) • axis i + (6 : ℝ) • axis (next i) := by
    unfold speed
    rw [kind_node, sector_node]
    rfl
  change ∑ e, forceAt (pull nl t h) v e = 0
  rw [outer_iff, not_le] at hv
  obtain ⟨i, he⟩ := kinds v hv
  have hr := (wall_dir i).symm
  rcases he with rfl | rfl | rfl | rfl
  · rw [wall_net, pull_wall hh, pull_spoke ht, pull_wall hh, ← wall_dir (next i), hr]
    module
  · rw [inner_net, h₂, pull_spoke ht, h₄, ha]
    simp only [pos, start_left, start_right, hb, hc, hr]
    module
  · rw [left_net, h₃, h₅, h₂, ha]
    simp only [pos, start_left, start_right, hb, hc]
    module
  · rw [right_net, h₄, h₆, h₃, ha]
    simp only [pos, start_left, start_right, hb, hc]
    module

end WantedExt.Biology.HexagonalSpringNetworkWanted.Mesh
