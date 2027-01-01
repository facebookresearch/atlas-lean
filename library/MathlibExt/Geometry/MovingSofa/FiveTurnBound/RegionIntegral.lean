/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.MeasureTheory.Measure.Lebesgue.AreaBySections

/-!
# Area between two continuous graphs

Bound the area of a set by integrating the lengths of the closed vertical
sections of a containing band. Suppose a nonempty connected set has bounded
horizontal projection and every point `(x,y)` of the set satisfies `f x ≤ y ≤ g x`
for continuous `f` and `g`. Then `f ≤ g` throughout the interval between
the extremes of the projection, even when one or both extremes are missing.
-/

namespace MovingSofa.FiveTurnBound

/-- Apply `MeasureTheory.volume_eq_ofReal_intervalIntegral_of_sections` to the
closed band on `[a,b]` with ordered continuous boundary functions and bound
the area of any subset by monotonicity. -/
private lemma band (K : Set (ℝ × ℝ)) (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (a b : ℝ) (hab : a ≤ b) (hfg : ∀ t ∈ Set.Icc a b, f t ≤ g t)
    (hk : ∀ z ∈ K, z.1 ∈ Set.Icc a b ∧ z.2 ∈ Set.Icc (f z.1) (g z.1)) :
    MeasureTheory.volume K ≤ ENNReal.ofReal (∫ t in a..b, g t - f t) := by
  let S := {z : ℝ × ℝ | z.1 ∈ Set.Icc a b ∧ z.2 ∈ Set.Icc (f z.1) (g z.1)}
  have hs : IsClosed S :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hf.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (hg.comp continuous_fst)))
  have he := MeasureTheory.volume_eq_ofReal_intervalIntegral_of_sections
    hs.measurableSet hf hg hab
    (fun _ hx _ hy => ⟨Set.Ioo_subset_Icc_self hx, Set.Ioo_subset_Icc_self hy⟩)
    (fun _ _ _ hy => hy.2)
    (fun _ hx => Set.eq_empty_of_forall_notMem fun _ hy => hx hy.1)
  refine (MeasureTheory.measure_mono (show K ⊆ S from fun z hz => hk z hz)).trans ?_
  rw [he]
  apply le_of_eq
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hab]
  exact fun t ht => max_eq_left (sub_nonneg.mpr (hfg t ht))

/-- Let `K` be a nonempty connected planar set with bounded first coordinates.
Let `f` and `g` be continuous on the line, with `f x ≤ y ≤ g x` at every
`(x,y) ∈ K`. If the signed integral of `g - f` on every interval `[l,r]`
with `l ≤ r` is at most `C`, the area of `K` is at most `ENNReal.ofReal C`. -/
public theorem volume_le_of_connected (K : Set (ℝ × ℝ)) (hK : IsConnected K)
    (a b : ℝ) (hb : ∀ z ∈ K, z.1 ∈ Set.Icc a b)
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hk : ∀ z ∈ K, z.2 ∈ Set.Icc (f z.1) (g z.1))
    (C : ℝ) (h : ∀ l r : ℝ, l ≤ r → (∫ t in l..r, g t - f t) ≤ C) :
    MeasureTheory.volume K ≤ ENNReal.ofReal C := by
  let X := Prod.fst '' K
  have hc : IsConnected (closure X) := (hK.image _ continuous_fst.continuousOn).closure
  have hsub : X ⊆ Set.Icc a b := Set.image_subset_iff.mpr (fun z hz => hb z hz)
  have hcp : IsCompact (closure X) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Icc)
  obtain ⟨l, hl, hmin⟩ := hcp.exists_isMinOn hc.nonempty continuousOn_id
  obtain ⟨r, hr, hmax⟩ := hcp.exists_isMaxOn hc.nonempty continuousOn_id
  have hlr : l ≤ r := hmin hr
  have hfg : closure X ⊆ {t | f t ≤ g t} := by
    refine closure_minimal ?_ (isClosed_le hf hg)
    rintro _ ⟨z, hz, rfl⟩
    exact (hk z hz).1.trans (hk z hz).2
  refine le_trans (band K f g hf hg l r hlr (fun t ht =>
    hfg (hc.isPreconnected.ordConnected.out hl hr ht)) ?_) (ENNReal.ofReal_le_ofReal (h l r hlr))
  intro z hz
  have hz' : z.1 ∈ closure X := subset_closure (Set.mem_image_of_mem _ hz)
  exact ⟨⟨hmin hz', hmax hz'⟩, hk z hz⟩

/-- A planar set with second coordinate in `[0,1]` has area at most
`ENNReal.ofReal d` if, at every height, its first coordinates lie in
a closed interval of nonnegative length `d` whose right endpoint is
a continuous function of height. -/
public theorem volume_le_horizontal (K : Set (ℝ × ℝ)) (u : ℝ → ℝ) (hu : Continuous u)
    (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ z ∈ K, z.2 ∈ Set.Icc (0 : ℝ) 1 ∧ z.1 ∈ Set.Icc (u z.2 - d) (u z.2)) :
    MeasureTheory.volume K ≤ ENNReal.ofReal d := by
  have hs : MeasureTheory.MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    MeasureTheory.Measure.measurePreserving_swap
  refine (MeasureTheory.measure_mono (Set.subset_preimage_image Prod.swap K)).trans
    ((hs.measure_preimage_le _).trans ?_)
  have hb := band (Prod.swap '' K) (fun t => u t - d) u (hu.sub continuous_const)
    hu 0 1 zero_le_one (fun t _ => sub_le_self _ hd) (by
      rintro _ ⟨z, hz, rfl⟩
      exact h z hz)
  simpa [intervalIntegral.integral_const] using hb

end MovingSofa.FiveTurnBound
