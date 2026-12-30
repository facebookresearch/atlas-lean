/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MovingSofa.FiveTurnBound.IntervalMatching
import MathlibExt.Geometry.MovingSofa.FiveTurnBound.RegionIntegral
import Mathlib.Tactic.Linarith

/-!
# Five pairs of affine bounds

At each of five orientations, a translated corridor gives two affine lower
bounds and the maximum of two affine functions as an upper bound. Combine
the five constraints with the initial horizontal strip. On either side
of a crossing one upper line and its parallel lower line control the
difference of the two envelopes after translation.
-/

namespace MovingSofa.FiveTurnBound

private lemma crossing (f g : ℝ → ℝ) (u v a b A B : ℝ) (h : 0 < u + v)
    (h₁ : ∀ t, u * t + A - a ≤ f t)
    (h₂ : ∀ t, -(v * t) + B - b ≤ f t)
    (h₃ : ∀ t, g t ≤ max (u * t + A) (-(v * t) + B)) :
    ∃ w : ℝ, (∀ t d, w ≤ t → g t - f (t + d) ≤ a - u * d) ∧
      (∀ t d, t ≤ w → g t - f (t - d) ≤ b - v * d) := by
  refine ⟨(B - A) / (u + v), ?_, ?_⟩
  · intro t d ht
    have ht' := (div_le_iff₀ h).mp ht
    have hg := h₃ t
    rw [max_eq_left (by linarith only [ht'])] at hg
    linarith only [hg, h₁ (t + d)]
  · intro t d ht
    have ht' := (le_div_iff₀ h).mp ht
    have hg := h₃ t
    rw [max_eq_right (by linarith only [ht'])] at hg
    linarith only [hg, h₂ (t - d)]

private lemma slopes (i : Fin 5) :
    0 < ((rising i.succ).1 : ℝ) ∧ 0 < ((falling i.castSucc).1 : ℝ) := by
  have h : ∀ j : Fin 5, 0 < (rising j.succ).1 ∧ 0 < (falling j.castSucc).1 := by
    decide +kernel
  exact_mod_cast h i

-- Even a single pair bounds the horizontal projection.
private lemma bounds (K : Set (ℝ × ℝ)) (u v a b A B : ℝ) (hu : 0 < u) (hv : 0 < v)
    (h : ∀ z ∈ K, z.2 ≤ 1 ∧ u * z.1 + A - a ≤ z.2 ∧ -(v * z.1) + B - b ≤ z.2) :
    ∃ l r : ℝ, ∀ z ∈ K, z.1 ∈ Set.Icc l r := by
  refine ⟨(B - b - 1) / v, (1 + a - A) / u, fun z hz => ?_⟩
  obtain ⟨hy, h₁, h₂⟩ := h z hz
  exact ⟨(div_le_iff₀ hv).mpr (by linarith), (le_div_iff₀ hu).mpr (by linarith)⟩

/-- Let a connected planar set lie in the horizontal strip `0 ≤ y ≤ 1`.
For each of the five pairs of slopes in `rising` and `falling`, suppose
there are intercepts `A i` and `B i` such that at every point of the set
the height lies below or on the maximum of the two lines and lies above
or on both lines lowered by their respective vertical offsets.
Then the area of the set is at most `237/100`. -/
public theorem volume_le_of_corners (K : Set (ℝ × ℝ)) (hK : IsConnected K)
    (hy : ∀ z ∈ K, z.2 ∈ Set.Icc (0 : ℝ) 1) (A B : Fin 5 → ℝ)
    (h : ∀ (i : Fin 5) (z : ℝ × ℝ), z ∈ K →
      let R := (rising i.succ).1 * z.1 + A i
      let L := -((falling i.castSucc).1 * z.1) + B i
      R - (rising i.succ).2 ≤ z.2 ∧ L - (falling i.castSucc).2 ≤ z.2 ∧ z.2 ≤ max R L) :
    MeasureTheory.volume K ≤ ENNReal.ofReal (237 / 100) := by
  let R := fun (i : Fin 5) (t : ℝ) => (rising i.succ).1 * t + A i
  let L := fun (i : Fin 5) (t : ℝ) => -((falling i.castSucc).1 * t) + B i
  let lower := fun i t => max (R i t - (rising i.succ).2) (L i t - (falling i.castSucc).2)
  let upper := fun i t => max (R i t) (L i t)
  let f := fun t => max 0 (Finset.univ.sup' Finset.univ_nonempty fun i => lower i t)
  let g := fun t => min 1 (Finset.univ.inf' Finset.univ_nonempty fun i => upper i t)
  have cr (i : Fin 5) : Continuous (R i) :=
    (continuous_const.mul continuous_id).add continuous_const
  have cl (i : Fin 5) : Continuous (L i) :=
    (continuous_const.mul continuous_id).neg.add continuous_const
  have hf : Continuous f := continuous_const.max
    (Continuous.finset_sup'_apply (f := lower) Finset.univ_nonempty fun i _ =>
      ((cr i).sub continuous_const).max ((cl i).sub continuous_const))
  have hg : Continuous g := continuous_const.min
    (Continuous.finset_inf'_apply (f := upper) Finset.univ_nonempty fun i _ =>
      (cr i).max (cl i))
  have hlow (i : Fin 5) (t : ℝ) : lower i t ≤ f t :=
    (Finset.le_sup' (fun j => lower j t) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hupp (i : Fin 5) (t : ℝ) : g t ≤ upper i t :=
    (min_le_right _ _).trans (Finset.inf'_le (fun j => upper j t) (Finset.mem_univ i))
  have hk (z : ℝ × ℝ) (hz : z ∈ K) : z.2 ∈ Set.Icc (f z.1) (g z.1) :=
    ⟨max_le (hy z hz).1 (Finset.sup'_le _ _ fun i _ =>
      max_le (h i z hz).1 (h i z hz).2.1),
      le_min (hy z hz).2 (Finset.le_inf' _ _ fun i _ => (h i z hz).2.2)⟩
  obtain ⟨l, r, hb⟩ := bounds K _ _ (rising 1).2 (falling 0).2 (A 0) (B 0)
    (slopes 0).1 (slopes 0).2 fun z hz => ⟨(hy z hz).2, (h 0 z hz).1, (h 0 z hz).2.1⟩
  have cross (i : Fin 5) := crossing f g _ _ (rising i.succ).2 (falling i.castSucc).2
    (A i) (B i) (add_pos (slopes i).1 (slopes i).2)
    (fun t => (le_max_left _ _).trans (hlow i t))
    (fun t => (le_max_right _ _).trans (hlow i t)) (hupp i)
  choose w hw using cross
  exact volume_le_of_connected K hK l r hb f g hf hg hk _
    (integral_le_of_five_corners f g hf hg (fun _ => le_max_left _ _)
      (fun _ => min_le_left _ _) w (fun i => (hw i).1) (fun i => (hw i).2))

end MovingSofa.FiveTurnBound
