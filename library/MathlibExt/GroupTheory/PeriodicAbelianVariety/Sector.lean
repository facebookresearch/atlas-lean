/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Spin
import Mathlib.Tactic.Linarith

/-! # Overlap controls at new rotation centres -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Spin.Region

open Metric Subgroup

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
  {δ : ℝ} {F : Family G X δ} {U : Region F} {s p q z a b : X} {g r : G}

/-- The old region and the new centres. -/
@[expose] public def patch (U : Region F) : Set X := U.W ∪ U.front

/-- A pole whose orbit under the enlarged subgroup misses the patch. -/
@[expose] public def Out (U : Region F) (z : X) : Prop :=
  z ∈ F.poles ∧ ∀ g ∈ U.more, g • z ∉ U.patch

/-- A pole on the next layer is far from the old region. -/
public theorem far (hs : s ∈ U.front) (ha : a ∈ U.W) : 1000 * δ ≤ dist s a := by
  simpa using U.exterior s a a hs.1 hs.2.1 ha ha

private theorem witness (hs : s ∈ U.front) (hp : p ∈ F.poles) (hne : s ≠ p) :
    ∃ a ∈ U.W, 900000 * δ ≤ gromovProduct p s a := by
  obtain ⟨h₀, _, x, hx, y, hy, he⟩ := hs
  have H := F.hyp.four_point s x p y
  have hp' := F.apart _ _ hp h₀ (Ne.symm hne)
  have hd := F.pos
  rcases min_choice (gromovProduct s x p) (gromovProduct s p y) with e | e
  · rw [e, gromovProduct_comm s x p] at H
    exact ⟨x, hx, by linarith [gromovProduct_add_gromovProduct₁₂ p s x]⟩
  · rw [e] at H
    exact ⟨y, hy, by linarith [gromovProduct_add_gromovProduct₁₂ p s y]⟩

private theorem patch_product (hp : p ∈ F.poles) {R : ℝ} (hR : R ≤ 10000 * δ)
    (h : ∀ x ∈ U.W, ∀ y ∈ U.W, R ≤ gromovProduct p x y)
    (ha : a ∈ U.patch) (hb : b ∈ U.patch) (hne : a ≠ p) (hne' : b ≠ p) :
    R - 2 * δ ≤ gromovProduct p a b := by
  have hd := F.pos
  have one {w : X} (hw : w ∈ U.patch) (hne : w ≠ p) (x : X) (hx : x ∈ U.W) :
      R - δ ≤ gromovProduct p w x := by
    rcases hw with hw | hw
    · linarith [h w hw x hx]
    obtain ⟨u, hu, he⟩ := witness hw hp hne
    exact fork F.hyp (by linarith : R ≤ gromovProduct p w u) (h u hu x hx)
  rcases hb with hb | hb
  · linarith [one ha hne b hb]
  obtain ⟨x, hx, he⟩ := witness hb hp hne'
  rw [gromovProduct_comm p b x] at he
  linarith [fork F.hyp (one ha hne x hx) (by linarith : R - δ ≤ gromovProduct p x b)]

/-- All other vertices of the patch point in one direction from a new pole. -/
public theorem sector (hs : s ∈ U.front) (ha : a ∈ U.patch) (hb : b ∈ U.patch)
    (hne : a ≠ s) (hne' : b ≠ s) : 998 * δ ≤ gromovProduct s a b := by
  have H := patch_product hs.1 (R := 1000 * δ) (by linarith [F.pos])
    (fun x hx y hy => U.exterior s x y hs.1 hs.2.1 hx hy) ha hb hne hne'
  linarith

/-- From a pole whose enlarged orbit misses the patch, every pair in the patch has overlap at
least `9998 * δ`. -/
public theorem Out.patch_product' (hz : U.Out z) (ha : a ∈ U.patch) (hb : b ∈ U.patch) :
    9998 * δ ≤ gromovProduct z a b := by
  have he : z ∉ U.patch := by simpa using hz.2 1 (one_mem _)
  have H := patch_product hz.1 (le_refl (10000 * δ)) (U := U)
    (fun x hx y hy => le_of_not_gt fun h => he (Or.inr
      ⟨hz.1, fun e => he (Or.inl e), x, hx, y, hy, h.le⟩)) ha hb
    (fun h => he (h ▸ ha)) (fun h => he (h ▸ hb))
  linarith

/-- The exterior is invariant under the new subgroup. -/
public theorem Out.smul (hz : U.Out z) (hg : g ∈ U.more) : U.Out (g • z) := by
  exact ⟨F.perm _ _ hz.1, fun r hr => by rw [← mul_smul]; exact hz.2 _ (mul_mem hr hg)⟩

variable [IsIsometricSMul G X]

omit [IsIsometricSMul G X] in
/-- The first centre of a nonempty chain belongs to the front. -/
public theorem Chain.first (c : U.Chain g (some s)) : s ∈ U.front := by
  cases c with | add hs _ _ _ _ => exact hs

omit [IsIsometricSMul G X] in
/-- Overlap bound at the first centre between any other patch point and the chain image of a
point of the old region. -/
public theorem Chain.depart {i : Option X} (c : U.Chain g i) (hb : b ∈ U.W) :
    ∀ s, i = some s → ∀ p ∈ U.patch, p ≠ s → gromovProduct s p (g • b) ≤ 20 * δ := by
  induction c with
  | base _ _ => simp
  | @add g r s q hs hr hn hq tail ih =>
    rintro _ hq' p hp hps
    cases hq'
    rw [mul_smul]
    apply F.turn _ _ _ _ hs.1 hr hn
    have hd := F.pos
    cases q with
    | none =>
      cases tail with
      | base a ha =>
        have h := U.action g b ha hb
        have hn' : g • b ≠ s := fun e => hs.2.1 (e ▸ h)
        linarith [sector hs hp (Or.inl h) hps hn']
    | some t =>
      have ht := tail.first
      have hne : t ≠ s := fun h => hq (congrArg some h)
      have h₁ := ih t rfl s (Or.inr hs) hne.symm
      have h₂ := F.apart s t hs.1 ht.1 hne.symm
      have h₃ : 998 * δ ≤ gromovProduct s t (g • b) := by
        linarith [gromovProduct_add_gromovProduct₁₂ s t (g • b)]
      linarith [fork F.hyp (sector hs hp (Or.inr ht) hps hne) h₃]

/-- Lower distance bound at the first centre, given the same bound from all front poles to the
old orbit of the initial point. -/
public theorem Chain.length {i : Option X} (c : U.Chain g i) {D : ℝ}
    (hb : b ∈ U.W) (hd : ∀ u ∈ U.H, ∀ s ∈ U.front, D ≤ dist s (u • b)) :
    ∀ s, i = some s → D ≤ dist s (g • b) := by
  induction c with
  | base _ _ => simp
  | @add g r s q hs hr hn hq tail ih =>
    rintro _ he; cases he
    have e := dist_smul r s (g • b)
    rw [F.fixed s r hs.1 hr] at e
    rw [mul_smul, e]
    cases q with
    | none => cases tail with | base _ hu => exact hd g hu s hs
    | some t =>
      have ht := tail.first
      have hne : t ≠ s := fun h => hq (congrArg some h)
      have H := tail.depart hb t rfl s (Or.inr hs) hne.symm
      rw [gromovProduct_eq, dist_comm t s] at H
      linarith [ih t rfl, F.apart s t hs.1 ht.1 hne.symm, F.pos]

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Spin.Region
