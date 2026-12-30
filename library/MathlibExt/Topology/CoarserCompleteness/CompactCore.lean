/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Topology.Algebra.Group.CompactOpen
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extending circle characters

A small circle-valued defect lifts to a bounded real defect. A convergent series over iterated
doublings corrects it. This permits continuous extension from an intersection of open subgroups
when those subgroups form a neighborhood basis of the intersection.
-/

open Set Filter Topology
open scoped Pointwise

namespace CoarserCompleteness

private abbrev T := AddCircle (1 : ℝ)

/-- Every nonzero element of an abelian group is detected by a circle character, without
any continuity requirement. -/
public theorem algebraic_character {G : Type*} [AddCommGroup G] {x : G} (hx : x ≠ 0) :
    ∃ χ : G →+ AddCircle (1 : ℝ), χ x ≠ 0 := by
  let i := (Rat.castHom ℝ).toAddMonoidHom
  let j : AddCircle (1 : ℚ) →+ T := QuotientAddGroup.map _ _ i (by
    intro y hy
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp [i]⟩)
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hx
  refine ⟨j.comp c, ?_⟩
  change j (c x) ≠ 0
  intro h
  apply hc
  generalize c x = z at h ⊢
  obtain ⟨q⟩ := z
  change ((q : ℝ) : T) = 0 at h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  refine (AddCircle.coe_eq_zero_iff _).mpr ⟨n, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hn ⊢
  exact_mod_cast hn

private theorem extend_open {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (W : AddSubgroup G) (hW : IsOpen (W : Set G)) (f : W →ₜ+ T) :
    ∃ g : G →ₜ+ T, ∀ w : W, g w = f w := by
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible T).extension_property_addMonoidHom W.subtype
    W.subtype_injective f.toAddMonoidHom
  have eq (w : W) : g w = f w := DFunLike.congr_fun hg w
  refine ⟨⟨g, continuous_of_continuousAt_zero g ?_⟩, eq⟩
  change Tendsto g (𝓝 0) (𝓝 (g 0))
  rw [← show map (fun x : W => (x : G)) (𝓝 0) = 𝓝 0 from
    hW.isOpenEmbedding_subtypeVal.map_nhds_eq (0 : W), tendsto_map'_iff, map_zero]
  simpa [Function.comp_def, eq] using f.continuous.continuousAt (x := 0) |>.tendsto

private lemma representative (x : T) : ∃ r : ℝ, (r : T) = x ∧ |r| = ‖x‖ := by
  obtain ⟨r⟩ := x
  refine ⟨r - round r, ?_, ?_⟩
  · have h : ((↑(round r) : ℝ) : T) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨round r, by simp⟩
    rw [AddCircle.coe_sub, h, sub_zero]
    rfl
  · change _ = ‖(r : T)‖
    simp [AddCircle.norm_eq]

private lemma small_zero {r : ℝ} (h : (r : T) = 0) (hr : |r| ≤ 1 / 2) : r = 0 := by
  have e := (AddCircle.norm_coe_eq_abs_iff 1 (x := r) one_ne_zero).mpr (by simpa using hr)
  rwa [h, norm_zero, eq_comm, abs_eq_zero] at e

private lemma small_double {x : T} (hx : ‖x‖ ≤ 1 / 4) : ‖x + x‖ = 2 * ‖x‖ := by
  obtain ⟨r, rfl, hr⟩ := representative x
  rw [← AddCircle.coe_add, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr, ← two_mul,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hr]
  rw [abs_one]
  linarith [abs_add_le r r]

private lemma continuous_of_small {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (f : G →+ T) (hf : ∀ᶠ y in 𝓝 0, ‖f y‖ ≤ 1 / 4) :
    Continuous f := by
  have shrink (n : ℕ) : ∀ᶠ y in 𝓝 0, ‖f y‖ ≤ (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => filter_upwards [hf] with y hy using by rw [pow_zero]; linarith
    | succ n ih =>
      have h : Tendsto (fun y : G => y + y) (𝓝 0) (𝓝 0) := by
        simpa using (show Tendsto (fun y : G => y + y) (𝓝 0) (𝓝 (0 + 0)) from
          tendsto_id.add tendsto_id)
      filter_upwards [hf, h.eventually ih] with y hy hz
      rw [map_add, small_double hy] at hz
      rw [pow_succ]
      linarith
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [shrink n] with y hy
  rw [dist_zero_right]
  exact hy.trans_lt hn

private lemma bounded_doubling {X : Type*} (D : X → X) (f : X → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hd : ∀ x, f (D x) = 2 * f x) (x : X) : f x = 0 := by
  have bound (n : ℕ) (y : X) : |f y| ≤ (1 / 2 : ℝ) ^ n := by
    induction n generalizing y with
    | zero => simpa using hf y
    | succ n ih =>
      have h := ih (D y)
      rw [hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
      rw [pow_succ]
      linarith
  by_contra ne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr ne) (by norm_num : (1 / 2 : ℝ) < 1)
  exact hn.not_ge (bound n x)

private lemma correction {G : Type*} [AddCommGroup G] (d : G → G → ℝ)
    (hb : ∀ x y, |d x y| ≤ 1 / 100) :
    ∃ u : G → ℝ, (∀ x, |u x| ≤ 1 / 100) ∧ (∀ x, 2 * u x = d x x + u (x + x)) := by
  let a (x : G) (n : ℕ) := (1 / 2 : ℝ) ^ n * (d (2 ^ n • x) (2 ^ n • x) / 2)
  let b (n : ℕ) := (1 / 2 : ℝ) ^ n * (1 / 200)
  have geo := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have sb : Summable b := geo.mul_right _
  have bd (x : G) (n : ℕ) : ‖a x n‖ ≤ b n := by
    dsimp [a, b]
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2:ℝ)^n),
      abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (by linarith [hb (2 ^ n • x) (2 ^ n • x)]) (by positivity)
  have sa (x : G) := sb.of_norm_bounded (bd x)
  refine ⟨fun x => ∑' n, a x n, fun x => ?_, fun x => ?_⟩
  · change |∑' n, a x n| ≤ 1 / 100
    rw [← Real.norm_eq_abs]
    have sn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) (bd x) sb
    refine (norm_tsum_le_tsum_norm sn).trans ?_
    refine (sn.tsum_le_tsum (bd x) sb).trans ?_
    dsimp [b]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  · have shift (n : ℕ) : a x (n+1) = 1 / 2 * a (x + x) n := by
      simp only [a, pow_succ, mul_smul, two_smul]
      ring
    change 2 * (∑' n, a x n) = d x x + ∑' n, a (x + x) n
    rw [(sa x).tsum_eq_zero_add, show a x 0 = d x x / 2 by simp [a]]
    simp_rw [shift, tsum_mul_left]
    ring

private lemma straighten {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (f : G → T) (hs : ∀ᶠ x in 𝓝 0, ‖f x‖ ≤ 1 / 100)
    (hf : ∀ x y, ‖f x + f y - f (x + y)‖ ≤ 1 / 100) :
    ∃ g : G →ₜ+ T, ∀ x, ‖f x - g x‖ ≤ 1 / 100 := by
  choose d hd ha using fun x y => representative (f x + f y - f (x + y))
  have hb (x y) : |d x y| ≤ 1 / 100 := (ha x y).trans_le (hf x y)
  obtain ⟨u, hu, he⟩ := correction d hb
  let v (p : G × G) := d p.1 p.2 - u p.1 - u p.2 + u (p.1 + p.2)
  have bv : ∀ p, |v p| ≤ 1 := by
    rintro ⟨x, y⟩
    change |d x y - u x - u y + u (x + y)| ≤ 1
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (hb x y)).1, (abs_le.mp (hb x y)).2,
      (abs_le.mp (hu x)).1, (abs_le.mp (hu x)).2, (abs_le.mp (hu y)).1,
      (abs_le.mp (hu y)).2, (abs_le.mp (hu (x+y))).1, (abs_le.mp (hu (x+y))).2]
  have dv (p : G × G) : v (p + p) = 2 * v p := by
    obtain ⟨x, y⟩ := p
    have hz : d (x+x) (y+y) - (d x y + d x y) + d x x + d y y - d (x+y) (x+y) = 0 := by
      apply small_zero
      · simp only [AddCircle.coe_sub, AddCircle.coe_add, hd, add_add_add_comm x x y y]
        abel
      · rw [abs_le]
        constructor <;> linarith [(abs_le.mp (hb (x+x) (y+y))).1,
          (abs_le.mp (hb (x+x) (y+y))).2, (abs_le.mp (hb x y)).1, (abs_le.mp (hb x y)).2,
          (abs_le.mp (hb x x)).1, (abs_le.mp (hb x x)).2, (abs_le.mp (hb y y)).1,
          (abs_le.mp (hb y y)).2, (abs_le.mp (hb (x+y) (x+y))).1, (abs_le.mp (hb (x+y) (x+y))).2]
    simp only [v, Prod.fst_add, Prod.snd_add, add_add_add_comm x x y y]
    linarith [he x, he y, he (x+y)]
  let g := AddMonoidHom.mk' (fun x => f x - (u x : T)) (by
    intro x y
    have h := bounded_doubling (fun p => p+p) v bv dv (x,y)
    change d x y - u x - u y + u (x + y) = 0 at h
    have hz := congrArg (fun r : ℝ => (r : T)) h
    simp only [AddCircle.coe_add, AddCircle.coe_sub, hd, AddCircle.coe_zero] at hz
    exact (sub_eq_zero.mp (by convert hz using 1; abel)).symm)
  have near (x : G) : ‖f x - g x‖ ≤ 1 / 100 := by
    change ‖f x - (f x - (u x : T))‖ ≤ 1 / 100
    rw [sub_sub_cancel, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr]
    · exact hu x
    · rw [abs_one]; linarith [hu x]
  refine ⟨⟨g, continuous_of_small g ?_⟩, near⟩
  filter_upwards [hs] with x hx
  linarith [near x, norm_sub_norm_le (g x) (f x), norm_sub_rev (g x) (f x)]

/-- A character on a subgroup extends continuously if every open set containing the subgroup
contains an open intermediate subgroup. The ambient abelian group need not be locally compact. -/
public theorem extend_character {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (K : AddSubgroup G)
    (hK : ∀ O : Set G, IsOpen O → (K : Set G) ⊆ O →
      ∃ W : AddSubgroup G, IsOpen (W : Set G) ∧ K ≤ W ∧ (W : Set G) ⊆ O)
    (χ : K →ₜ+ AddCircle (1 : ℝ)) :
    ∃ g : G →ₜ+ AddCircle (1 : ℝ), ∀ x : K, g x = χ x := by
  have small : {x : K | ‖χ x‖ ≤ 1 / 100} ∈ 𝓝 0 := by
    have ht : Tendsto χ (𝓝 0) (𝓝 0) := by simpa using (map_continuous χ).tendsto 0
    filter_upwards [Metric.tendsto_nhds.mp ht (1/100) (by norm_num)] with x hx
    exact le_of_lt (by simpa using hx)
  rw [nhds_subtype_eq_comap, mem_comap] at small
  obtain ⟨A, hA, ha⟩ := small
  obtain ⟨B, hB, _, _, hBB⟩ := exists_closed_nhds_zero_neg_eq_add_subset hA
  obtain ⟨U, hU, _, hneg, hUU⟩ := exists_closed_nhds_zero_neg_eq_add_subset hB
  have h0 := mem_of_mem_nhds hU
  have inc : U ⊆ B := (subset_add_left _ h0).trans hUU
  obtain ⟨W, hW, le, sub⟩ := hK (K + interior U) (IsOpen.add_left isOpen_interior)
    (subset_add_left _ (mem_interior_iff_mem_nhds.mpr hU))
  have close (y : W) : ∃ x : K, (y : G) - x ∈ U := by
    obtain ⟨k, hk, u, hu, e⟩ := Set.mem_add.mp (sub y.property)
    refine ⟨⟨k, hk⟩, ?_⟩
    change (y : G) - k ∈ U
    rw [← e, add_sub_cancel_left]
    exact interior_subset hu
  choose p hp using close
  have neg {a : G} (h : a ∈ U) : -a ∈ U := hneg ▸ neg_mem_neg.mpr h
  have near : ∀ᶠ y : W in 𝓝 0, ‖χ (p y)‖ ≤ 1 / 100 := by
    have hv : Tendsto (fun y : W => (y : G)) (𝓝 0) (𝓝 0) := continuous_subtype_val.tendsto _
    filter_upwards [hv hU] with y hy
    apply ha
    change (p y : G) ∈ A
    apply (subset_add_left _ (mem_of_mem_nhds hB)).trans hBB
    have h := hUU (add_mem_add hy (neg (hp y)))
    simpa [sub_eq_add_neg, add_assoc] using h
  have defect (y z : W) : ‖χ (p y) + χ (p z) - χ (p (y+z))‖ ≤ 1 / 100 := by
    rw [← map_add, ← map_sub]
    apply ha
    change (p y : G) + p z - p (y + z) ∈ A
    have h := hBB (add_mem_add (hUU (add_mem_add (neg (hp y)) (neg (hp z)))) (inc (hp (y+z))))
    convert h using 1
    rw [AddSubgroup.coe_add]
    abel
  obtain ⟨f, hf⟩ := straighten (fun y => χ (p y)) near defect
  obtain ⟨g, hg⟩ := extend_open W hW f
  have closeK (x : K) : ‖χ x - g x‖ ≤ 1 / 4 := by
    let y := AddSubgroup.inclusion le x
    have hy : ‖χ x - χ (p y)‖ ≤ 1 / 100 := by
      rw [← map_sub]
      exact ha ((subset_add_left _ (mem_of_mem_nhds hB)).trans hBB (inc (hp y)))
    change ‖χ x - g (y : G)‖ ≤ 1 / 4
    rw [hg]
    have h := norm_add_le (χ x - χ (p y)) (χ (p y) - f y)
    rw [sub_add_sub_cancel] at h
    linarith [hf y]
  refine ⟨g, fun x => (sub_eq_zero.mp (norm_eq_zero.mp ?_)).symm⟩
  apply bounded_doubling (fun y => y + y) (fun y : K => ‖χ y - g y‖) _ _ x
  · intro y
    rw [abs_of_nonneg (norm_nonneg _)]
    linarith [closeK y]
  · intro y
    rw [map_add, AddSubgroup.coe_add, map_add, ← sub_add_sub_comm, small_double (closeK y)]

end CoarserCompleteness
