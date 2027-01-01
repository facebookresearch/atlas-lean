/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Sector
import Mathlib.Tactic.Linarith

/-! # Separation of the exterior from the new orbit -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Spin.Region

open Metric Subgroup

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ : ℝ} {F : Family G X δ} {U : Region F} {s p q z a b : X} {g r : G}

omit [IsIsometricSMul G X] in
private theorem little {B : X} (hz : U.Out z) (hp : p ∈ U.patch)
    (ha : 9500 * δ ≤ gromovProduct z p a) (hb : gromovProduct z a B < 9000 * δ)
    (hs : s ∈ U.patch) : gromovProduct z s B < 9004 * δ := by
  have h₁ := trim F.hyp hb.le (by rw [gromovProduct_comm z a p]; linarith [F.pos] :
    9000 * δ + δ < gromovProduct z a p)
  have h₂ := trim F.hyp h₁ (by linarith [hz.patch_product' hp hs, F.pos] :
    9000 * δ + δ + δ < gromovProduct z p s)
  linarith [F.pos]

/-- Overlap bound at an exterior pole for the image of an old point along a chain, under the
stated patch, direction and first-centre hypotheses. -/
private theorem Chain.outside {i : Option X} (c : U.Chain g i) (hb : b ∈ U.W) (hz : U.Out z)
    (hp : p ∈ U.patch) (ha : 9500 * δ ≤ gromovProduct z p a)
    (prev : ∀ s, i = some s → p ≠ s ∧ 100 * δ ≤ gromovProduct s p a) :
    9000 * δ ≤ gromovProduct z a (g • b) := by
  induction c generalizing p z a with
  | base u hu =>
    by_contra! hf
    have hq : u • b ∈ U.patch := Or.inl (U.action _ _ hu hb)
    linarith [little hz hp ha hf hq, hz.patch_product' hq hq, F.pos]
  | @add g r s q hs hr hn hq tail ih =>
    by_contra! hf
    rw [mul_smul] at hf
    obtain ⟨he, h₀⟩ := prev s rfl
    have h₁ := little hz hp ha hf (Or.inr hs)
    have hext : z ∉ U.patch := by simpa using hz.2 1 (one_mem _)
    have hzs := F.apart s z hs.1 hz.1 (fun e => hext (e ▸ (show s ∈ U.patch from Or.inr hs)))
    have hd := F.pos
    have h₂ : gromovProduct s p (r • g • b) ≤ 20 * δ := by
      have C := Chain.add hs hr hn hq tail
      simpa only [mul_smul] using C.depart hb s rfl p hp he
    have h₃ := trim F.hyp h₂ (by linarith)
      (c := a)
    have h₄ : 20 * δ + δ + δ < gromovProduct s (r • g • b) z := by
      rw [gromovProduct_comm]
      linarith [gromovProduct_add_gromovProduct₁₂ s z (r • g • b)]
    rw [gromovProduct_comm s a (r • g • b)] at h₃
    have h₅ := trim F.hyp h₃ h₄
    have h₆ : 9500 * δ ≤ gromovProduct z s a := by
      linarith [gromovProduct_add_gromovProduct₁₂ s z a]
    have hfix : r⁻¹ • s = s := F.fixed s r⁻¹ hs.1 (inv_mem hr)
    have hz' := hz.smul (inv_mem (U.rotation hs hr))
    have ha' : 9500 * δ ≤ gromovProduct (r⁻¹ • z) s (r⁻¹ • a) := by
      simpa only [hfix, translated] using (show 9500 * δ ≤
        gromovProduct (r⁻¹ • z) (r⁻¹ • s) (r⁻¹ • a) by rwa [translated])
    have prev' : ∀ t, q = some t → s ≠ t ∧ 100 * δ ≤ gromovProduct t s (r⁻¹ • a) := by
      rintro t rfl
      have ht := tail.first
      have hne : t ≠ s := fun e => hq (congrArg some e)
      have H := F.turn s p t r hs.1 hr hn (by
        linarith [sector hs hp (Or.inr ht) he hne])
      have J := trim F.hyp H (by linarith : 20 * δ + δ < gromovProduct s p a)
      have hh : gromovProduct s (r⁻¹ • a) t ≤ 20 * δ + δ := by
        have e := translated r s (r⁻¹ • a) t
        rw [F.fixed _ _ hs.1 hr, smul_inv_smul] at e
        rwa [← e]
      rw [gromovProduct_comm] at hh
      exact ⟨hne.symm, by linarith [F.apart s t hs.1 ht.1 hne.symm,
        gromovProduct_add_gromovProduct₁₂ s t (r⁻¹ • a)]⟩
    have H := ih hz' (Or.inr hs) ha' prev'
    have e := translated r (r⁻¹ • z) (r⁻¹ • a) (g • b)
    rw [smul_inv_smul, smul_inv_smul] at e
    rw [e] at hf
    exact not_lt.mpr H hf

/-- At an exterior pole, images of old points by the enlarged subgroup have overlap at least
`9000 * δ`. -/
public theorem Out.orbit (hz : U.Out z) {u w : G} (hu : u ∈ U.more) (hw : w ∈ U.more)
    (ha : a ∈ U.W) (hb : b ∈ U.W) : 9000 * δ ≤ gromovProduct z (u • a) (w • b) := by
  have h₁ := hz.smul (inv_mem hu)
  obtain ⟨q, hq⟩ := U.reduced (mul_mem (inv_mem hu) hw)
  have h₂ : a ∈ U.patch := Or.inl ha
  have H := hq.outside (p := a) (a := a) hb h₁ h₂ (by linarith [h₁.patch_product' h₂ h₂, F.pos])
    (by
      rintro s rfl
      have hs := hq.first
      rw [gromovProduct_self]
      exact ⟨fun e => hs.2.1 (e ▸ ha), by linarith [far hs ha, F.pos]⟩)
  rw [← translated u, smul_inv_smul, ← mul_smul, mul_inv_cancel_left] at H
  exact H

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Spin.Region
