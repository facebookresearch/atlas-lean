/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.OneRelatorCoherence.HNNSubgroup

/-!
# One-relator groups as HNN extensions of shorter one-relator groups
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal

open MathlibExt.GroupTheory.Internal.Freiheitssatz

open FreeGroup MathlibExt.GroupTheory.Internal.Freiheitssatz.Magnus

section MagnusHNN

-- Over a finite alphabet the set of letters in a bounded height interval is finite.
theorem finite_Win {X : Type} [Finite X] (t : X) (a b : ℤ) :
    Finite (Win t (fun _ => a) (fun _ => b)) := by
  let f : Win t (fun _ => a) (fun _ => b) → Other t × Set.Icc a b := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
  have hf : Function.Injective f := by
    rintro ⟨⟨x, i⟩, h⟩ ⟨⟨y, j⟩, h'⟩ hxy
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    rfl
  have : Finite (Set.Icc a b) := (Set.finite_Icc a b)
  exact Finite.of_injective f hf

-- A power in the rewritten word gives a power of the same exponent at exponent sum zero.
theorem eq_pow_of_rewrite {X : Type} [DecidableEq X] (t : X) (r : FreeGroup X)
    (hσ : (toSplit t r).right = 1) {W : Type} (f : W → Other t × ℤ) (rI : FreeGroup W)
    (hrI : FreeGroup.map f rI = (toSplit t r).left) (v : FreeGroup W) (k : ℕ)
    (hv : rI = v ^ k) : ∃ w : FreeGroup X, r = w ^ k := by
  refine ⟨ofSplit t (SemidirectProduct.inl (FreeGroup.map f v)), ?_⟩
  have h1 : toSplit t r = SemidirectProduct.inl (toSplit t r).left := by
    apply SemidirectProduct.ext
    · rfl
    · rw [hσ]; rfl
  rw [← map_pow, ← map_pow, ← map_pow, ← hv, hrI, ← h1, ofSplit_toSplit_apply]

-- The interval of heights, rewritten relator and omitted letters at both ends.
theorem magnus_window_data {X : Type} [DecidableEq X] (r : FreeGroup X)
    (hr : IsCyclicallyReduced r.toWord) (t : X) (hσ : (toSplit t r).right = 1)
    (hhead : ∃ q ∈ r.toWord.head?, q.1 ≠ t) :
    ∃ (a b : ℤ) (rI : FreeGroup (Win t (fun _ => a) (fun _ => b)))
      (zt zb : Win t (fun _ => a) (fun _ => b)), a ≤ 0 ∧ 0 ≤ b ∧
      IsCyclicallyReduced rI.toWord ∧ rI.toWord.length = (rewriteAux t 0 r.toWord).length ∧
      FreeGroup.map Subtype.val rI = (toSplit t r).left ∧ FS rI zt ∧ FS rI zb ∧
      ¬ zt.1.2 < b ∧ ¬ a < zb.1.2 := by
  classical
  set L := r.toWord with hLdef
  have hrL : r = FreeGroup.mk L := FreeGroup.mk_toWord.symm
  have hσL : expSumList t L = 0 := by
    have h1 := toSplit_mk_right t L
    rw [← hrL, hσ] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    simpa using h2.symm
  set out := rewriteAux t 0 L with hout
  have hcr : IsCyclicallyReduced out := isCyclicallyReduced_rewriteAux t L hr hσL
  set hs := out.map (fun q => q.1.2) with hhs
  set a := lmin hs with hadef
  set b := lmax hs with hbdef
  have ha0 : a ≤ 0 := (lmin_le hs).1
  have hb0 : 0 ≤ b := (le_lmax hs).1
  have hin : ∀ q ∈ out, a ≤ q.1.2 ∧ q.1.2 ≤ b := fun q hq =>
    ⟨(lmin_le hs).2 _ (List.mem_map_of_mem hq), (le_lmax hs).2 _ (List.mem_map_of_mem hq)⟩
  -- the first letter is not `t`, so height `0` occurs
  obtain ⟨q₀, hq₀, hq₀t⟩ := hhead
  have h0mem : (0 : ℤ) ∈ hs := by
    rcases hL : L with _ | ⟨p, L'⟩
    · rw [hL] at hq₀; simp at hq₀
    · rw [hL] at hq₀
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq₀
      subst hq₀
      have : out = ((⟨p.1, hq₀t⟩, 0), p.2) :: rewriteAux t 0 L' := by
        rw [hout, hL]
        obtain ⟨x, c⟩ := p
        simp only at hq₀t
        simp [rewriteAux, hq₀t]
      rw [hhs, this]
      simp
  have hamem : a ∈ hs := by
    rcases lmin_attained hs with h | h
    · rw [← hadef] at h; rw [h]; exact h0mem
    · exact h
  have hbmem : b ∈ hs := by
    rcases lmax_attained hs with h | h
    · rw [← hbdef] at h; rw [h]; exact h0mem
    · exact h
  -- the window
  let μ : Other t → ℤ := fun _ => a
  let ν : Other t → ℤ := fun _ => b
  let outI : List (Win t μ ν × Bool) :=
    out.attach.map fun q => (⟨q.1.1, hin q.1 q.2⟩, q.1.2)
  have houtI : outI.map (fun p => (p.1.val, p.2)) = out := by
    simp only [outI, List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val out]
    rfl
  have houtI_cr : IsCyclicallyReduced outI := by
    have := (isCyclicallyReduced_map_iff Subtype.val Subtype.val_injective outI)
    rw [houtI] at this
    exact this.mp hcr
  set rI : FreeGroup (Win t μ ν) := FreeGroup.mk outI with hrIdef
  have hrIw : rI.toWord = outI := by
    rw [hrIdef, FreeGroup.toWord_mk, houtI_cr.isReduced.reduce_eq]
  have hrIcr : IsCyclicallyReduced rI.toWord := hrIw ▸ houtI_cr
  have hrIlen : rI.toWord.length = out.length := by
    rw [hrIw]
    simp [outI]
  have hFS : ∀ z, Occurs rI z → FS rI z := fun z hz =>
    PresentedGroup.freiheitssatz rI hrIcr {x | x ≠ z} z (by simp) hz
  have hrI : FreeGroup.map Subtype.val rI = (toSplit t r).left := by
    rw [hrIdef, FreeGroup.map.mk, houtI, hrL, toSplit_mk_left]
  have hocc : ∀ (q) (hq : q ∈ out), Occurs rI (⟨q.1, hin q hq⟩ : Win t μ ν) := by
    intro q hq
    refine ⟨q.2, ?_⟩
    rw [hrIw]
    exact List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_attach _ _, rfl⟩
  obtain ⟨qt, hqt, hqtb⟩ := List.mem_map.mp hbmem
  obtain ⟨qb, hqb, hqba⟩ := List.mem_map.mp hamem
  set zt : Win t μ ν := ⟨qt.1, hin qt hqt⟩
  set zb : Win t μ ν := ⟨qb.1, hin qb hqb⟩
  have hzt' : ¬ zt.1.2 < ν zt.1.1 := by
    change ¬ qt.1.2 < b
    rw [hqtb]; exact lt_irrefl _
  have hzb' : ¬ μ zb.1.1 < zb.1.2 := by
    change ¬ a < qb.1.2
    rw [hqba]; exact lt_irrefl _
  exact ⟨a, b, rI, zt, zb, ha0, hb0, hrIcr, hrIlen, hrI, hFS zt (hocc qt hqt),
    hFS zb (hocc qb hqb), hzt', hzb'⟩

private theorem exists_magnus_hnn_head {X : Type} [DecidableEq X] [Finite X] (r : FreeGroup X)
    (hr : IsCyclicallyReduced r.toWord) (t : X) (hσ : (toSplit t r).right = 1)
    (hhead : ∃ q ∈ r.toWord.head?, q.1 ≠ t) :
    ∃ (W : Type) (_ : DecidableEq W) (_ : Finite W) (rI : FreeGroup W)
      (A B : Subgroup (PresentedGroup ({rI} : Set (FreeGroup W)))) (φ : A ≃* B)
      (e : PresentedGroup ({r} : Set (FreeGroup X)) ≃* HNNExtension _ A B φ),
      IsCyclicallyReduced rI.toWord ∧
      rI.toWord.length = (rewriteAux t 0 r.toWord).length ∧
      e (PresentedGroup.of t) = HNNExtension.t ∧
      (∀ x, x ≠ t → ∃ h, e (PresentedGroup.of x) = HNNExtension.of h) ∧
      ∀ (v : FreeGroup W) (k : ℕ), rI = v ^ k → ∃ w : FreeGroup X, r = w ^ k := by
  classical
  obtain ⟨a, b, rI, zt, zb, ha0, hb0, hrIcr, hrIlen, hrI, hfsT, hfsB, hzt', hzb'⟩ :=
    magnus_window_data r hr t hσ hhead
  let μ : Other t → ℤ := fun _ => a
  let ν : Other t → ℤ := fun _ => b
  let φ := shiftPhi rI zt zb hfsT hfsB hzt' hzb'
  have hφ' := shiftPhi_of rI zt zb hfsT hfsB hzt' hzb'
  let E := magnusHNNEquiv rI φ hφ' (fun _ => 0) (fun _ => ha0) (fun _ => hb0) r hσ hrI
  refine ⟨Win t μ ν, inferInstance, finite_Win t a b, rI, lowerSub rI, upperSub rI, φ, E, hrIcr,
    hrIlen, ?_, ?_, fun v k hv => eq_pow_of_rewrite t r hσ Subtype.val rI hrI v k hv⟩
  · change presentedToHNN rI φ hφ' (fun _ => 0) (fun _ => ha0) (fun _ => hb0) r hσ hrI
      (PresentedGroup.of t) = _
    rw [presentedToHNN, PresentedGroup.toGroup.of, toSplit_of_self, splitToHNN,
      SemidirectProduct.lift_inr]
    simp
  · intro x hx
    refine ⟨PresentedGroup.of (⟨(⟨x, hx⟩, 0), ha0, hb0⟩ : Win t μ ν), ?_⟩
    change presentedToHNN rI φ hφ' (fun _ => 0) (fun _ => ha0) (fun _ => hb0) r hσ hrI
      (PresentedGroup.of x) = _
    rw [presentedToHNN, PresentedGroup.toGroup.of, toSplit_of_ne t hx, splitToHNN,
      SemidirectProduct.lift_inl, FreeGroup.lift_apply_of]
    simp only [sub_self, zpow_zero, one_mul, neg_zero, mul_one]
    rfl

-- An HNN decomposition keeping track of lengths, generators and powers.
theorem exists_magnus_hnn {X : Type} [DecidableEq X] [Finite X] (r : FreeGroup X)
    (hr : IsCyclicallyReduced r.toWord) (t : X) (hσ : (toSplit t r).right = 1)
    (hx : ∃ p ∈ r.toWord, p.1 ≠ t) :
    ∃ (W : Type) (_ : DecidableEq W) (_ : Finite W) (rI : FreeGroup W)
      (A B : Subgroup (PresentedGroup ({rI} : Set (FreeGroup W)))) (φ : A ≃* B)
      (e : PresentedGroup ({r} : Set (FreeGroup X)) ≃* HNNExtension _ A B φ),
      IsCyclicallyReduced rI.toWord ∧
      rI.toWord.length = r.toWord.countP (fun p => p.1 ≠ t) ∧
      e (PresentedGroup.of t) = HNNExtension.t ∧
      (∀ x, x ≠ t → ∃ h, e (PresentedGroup.of x) = HNNExtension.of h) ∧
      ∀ (v : FreeGroup W) (k : ℕ), rI = v ^ k → ∃ w : FreeGroup X, r = w ^ k := by
  classical
  obtain ⟨p, hp, hpt⟩ := hx
  obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hp
  obtain ⟨hcr, g, hg⟩ := rotate_props r.toWord hr k
  have hconj : g * r * g⁻¹ = FreeGroup.mk (r.toWord.rotate k) := by
    rw [hg, FreeGroup.mk_toWord]
  have hw : (g * r * g⁻¹).toWord = r.toWord.rotate k := by
    rw [hconj, FreeGroup.toWord_mk, hcr.isReduced.reduce_eq]
  obtain ⟨W, _, _, rI, A, B, φ, e, h1, h2, h3, h4, h5⟩ := exists_magnus_hnn_head (g * r * g⁻¹)
    (hw ▸ hcr) t (toSplit_conj_right t g r hσ) ⟨p, by
      rw [hw, List.head?_rotate hk, List.getElem?_eq_getElem hk, hkp]
      rfl, hpt⟩
  refine ⟨W, inferInstance, inferInstance, rI, A, B, φ, (conjEquiv r g).trans e, h1, ?_, h3, h4,
    fun v j hv => ?_⟩
  · rw [h2, length_rewriteAux_eq_countP, hw]
    exact (List.rotate_perm r.toWord k).countP_eq _
  · obtain ⟨w, hw'⟩ := h5 v j hv
    refine ⟨g⁻¹ * w * g, ?_⟩
    have hc : (g⁻¹ * w * g) ^ j = g⁻¹ * w ^ j * g := by
      simpa using conj_pow (a := g⁻¹) (b := w) (i := j)
    rw [hc, ← hw']
    group

end MagnusHNN

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal
