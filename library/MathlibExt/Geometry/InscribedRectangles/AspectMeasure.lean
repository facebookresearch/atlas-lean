/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.InscribedRectangles.Tournament
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measuring the set of folded phase differences

Around each point of a finite prime grid in the compact incidence set put a half-open
interval of length `2/p`. These intervals are disjoint and eventually contained in any
given open neighborhood. The estimate needs no measurability of a larger target set.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.InscribedRectangles.Linking.Bands

open Filter Set Real MeasureTheory Metric
open scoped ENNReal

/-- Folded parameters `r` in `[0,1]` for which some pair of bands with phase difference
`r/2` has a common point. This includes zero. -/
def hits (B : Bands) : Set ℝ := {r | r ∈ Icc (0 : ℝ) 1 ∧ ¬ B.Missing (r / 2)}

variable {B : Bands} (K : B.Completion)

private abbrev Param := ℝ × ℝ × (ℝ × ℝ) × ℝ × ℝ

include K in
/-- The incidence set of a phase-periodic family admitting a completion is compact. -/
private theorem hits_compact : IsCompact B.hits := by
  let I := Icc (0 : ℝ) 1
  let U : Set Param := I ×ˢ I ×ˢ (I ×ˢ I) ×ˢ I ×ˢ I
  let f := fun p : Param ↦ B.point p.2.1 p.2.2.1.1 p.2.2.1.2
  let g := fun p : Param ↦ B.point (p.2.1 + p.1/2) p.2.2.2.1 p.2.2.2.2
  have hI : IsCompact I := isCompact_Icc
  have hU : IsCompact U := hI.prod (hI.prod ((hI.prod hI).prod (hI.prod hI)))
  have hf : Continuous f := B.continuous.comp (continuous_snd.fst.prodMk continuous_snd.snd.fst)
  have hg : Continuous g := B.continuous.comp ((continuous_snd.fst.add
    (continuous_fst.div_const 2)).prodMk continuous_snd.snd.snd)
  have he : B.hits = Prod.fst '' (U ∩ {p | f p = g p}) := by
    ext r
    constructor
    · rintro ⟨hr, h⟩
      unfold Missing Separate at h
      push Not at h
      obtain ⟨x, u, hu, t, ht, v, hv, s, hs, e⟩ := h
      have hper : Function.Periodic B.point 1 := K.periodic
      have hshift (y : ℝ) : B.point (y - (⌊x⌋ : ℝ)) = B.point y := by
        simpa only [zsmul_eq_mul, mul_one] using hper.sub_zsmul_eq (x := y) ⌊x⌋
      refine ⟨(r, Int.fract x, (u,t), v,s), ⟨⟨hr, ⟨Int.fract_nonneg x,
        (Int.fract_lt_one x).le⟩, ⟨hu,ht⟩, hv,hs⟩, ?_⟩, rfl⟩
      change B.point (Int.fract x) u t = B.point (Int.fract x + r / 2) v s
      rw [Int.fract, hshift, sub_add_eq_add_sub, hshift, e]
    · rintro ⟨⟨r,x,⟨u,t⟩,v,s⟩, ⟨⟨hr,_,⟨hu,ht⟩,hv,hs⟩,e⟩, rfl⟩
      exact ⟨hr, fun h ↦ h x u hu t ht v hv s hs e⟩
  rw [he]
  exact (hU.inter_right (isClosed_eq hf hg)).image continuous_fst

private def interval (p j : ℕ) : Set ℝ :=
  Ioc (2 * ((j : ℝ) / p) - 1 / p) (2 * ((j : ℝ) / p) + 1 / p)

private lemma pack {U Y : Set ℝ} {δ : ℝ} (hu : thickening δ Y ⊆ U) {p : ℕ}
    (hp : 0 < (p : ℝ)) (hδ : 1 / (p : ℝ) < δ) (T : Finset ℕ)
    (ht : ∀ j ∈ T, 2 * ((j : ℝ) / p) ∈ Y) :
    ENNReal.ofReal (T.card * (2 / (p : ℝ))) ≤ volume U := by
  have hsub : (⋃ j ∈ T, interval p j) ⊆ U := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
    apply hu
    refine mem_thickening_iff.mpr ⟨_, ht j hj, ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd {i j : ℕ} (h : i < j) : Disjoint (interval p i) (interval p j) := by
    apply Ioc_disjoint_Ioc_of_le
    have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    field_simp
    linarith
  have hdis : (T : Set ℕ).PairwiseDisjoint (interval p) := by
    intro i _ j _ h
    exact h.lt_or_gt.elim hd (fun e ↦ (hd e).symm)
  refine le_trans ?_ (measure_mono hsub)
  rw [measure_biUnion_finset hdis (fun _ _ ↦ measurableSet_Ioc)]
  have e (j : ℕ) : volume (interval p j) = ENNReal.ofReal (2 / (p : ℝ)) := by
    rw [interval, volume_Ioc]
    congr 1
    ring
  simp only [e, ← ENNReal.ofReal_sum_of_nonneg (fun j (_ : j ∈ T) ↦
    (show 0 ≤ 2 / (p : ℝ) by positivity)), Finset.sum_const, nsmul_eq_mul, le_refl]

include K in
/-- Every family admitting reference completions has folded incidence measure at least
one third. -/
theorem volume_hits : 1 / 3 ≤ volume B.hits := by
  by_contra! h
  obtain ⟨U, hu, ho, hv⟩ := B.hits.exists_isOpen_lt_of_lt _ h
  obtain ⟨δ, hδ, he⟩ := (hits_compact K).exists_thickening_subset_open ho hu
  have hfin : volume U ≠ ∞ := (hv.trans_le le_top).ne
  have hreal : (volume U).toReal < 1 / 3 := by
    simpa using (ENNReal.toReal_lt_toReal hfin (by norm_num)).mpr hv
  have hgap : 0 < 1 - 3 * (volume U).toReal := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / δ) (2 / (1 - 3 * (volume U).toReal)))
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes n
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (hn.trans_le (Nat.cast_le.mpr hnp))
  have hsmall : 1 / (p : ℝ) < δ := by
    rw [div_lt_iff₀ hpos, mul_comm]
    exact (div_lt_iff₀ hδ).mp h₁
  obtain ⟨T, ht, hs⟩ := many_hits K hp
  have e : ENNReal.ofReal (T.card * (2 / (p : ℝ))) ≤ volume U := by
    apply pack he hpos hsmall
    intro j hj
    obtain ⟨h₃,h₄⟩ := hs j hj
    refine ⟨⟨by positivity, ?_⟩, ?_⟩
    · rw [← mul_div_assoc, div_le_one hpos]
      exact_mod_cast h₃
    · rwa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hbound := ENNReal.toReal_mono hfin e
  rw [ENNReal.toReal_ofReal (by positivity), ← mul_div_assoc, div_le_iff₀ hpos] at hbound
  have hcard : (p : ℝ) ≤ 6 * T.card + 2 := by exact_mod_cast ht
  rw [div_lt_iff₀ hgap] at h₂
  nlinarith

end MathlibExt.Geometry.InscribedRectangles.Linking.Bands
