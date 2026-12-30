/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.OneRelatorCoherence.Weighted
public import MathlibExt.GroupTheory.OneRelatorCoherence.MagnusHNN

/-!
# Embedding the presentation on a height interval
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal.WindowEmbedding

open MathlibExt.GroupTheory.Internal.Freiheitssatz
open MathlibExt.GroupTheory.Internal.Freiheitssatz.Magnus
open FreeGroup Weighted

-- A retained letter viewed as an element distinct from the stable letter.
def ltr {Z : Type} (z : Z) : Other (none : Option Z) := ⟨some z, Option.some_ne_none z⟩

-- Embed the presentation in the finite height interval into the original group.
theorem exists_window {Z : Type} [DecidableEq Z] [Finite Z] (L : List ((Z × ℤ) × Bool))
    (hL : IsCyclicallyReduced L) (hne : L ≠ []) (r : FreeGroup (Option Z))
    (hσ : (toSplit none r).right = 1)
    (hleft : (toSplit none r).left =
      FreeGroup.mk (L.map fun q => ((ltr q.1.1, q.1.2), q.2))) :
    ∃ (W : Type) (_ : DecidableEq W) (_ : Finite W) (e : W → Z × ℤ) (rI : FreeGroup W),
      Function.Injective e ∧ (∀ z, ∃ q, (e q).1 = z) ∧ IsCyclicallyReduced rI.toWord ∧
      rI.toWord.map (fun q => (e q.1, q.2)) = L ∧
      ∃ β : PresentedGroup ({rI} : Set (FreeGroup W)) →* PresentedGroup ({r} : Set _),
        Function.Injective β ∧ ∀ q, β (PresentedGroup.of q) =
          PresentedGroup.mk _ (FreeGroup.of none ^ (e q).2 * FreeGroup.of (some (e q).1) *
            (FreeGroup.of none ^ (e q).2)⁻¹) := by
  classical
  set hs : Finset ℤ := (L.map fun q => q.1.2).toFinset with hhs
  have hsne : hs.Nonempty := by
    obtain ⟨q, L', rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨q.1.2, by simp [hhs]⟩
  set a := hs.min' hsne with ha
  set b := hs.max' hsne with hb
  have hin : ∀ q ∈ L, a ≤ q.1.2 ∧ q.1.2 ≤ b := fun q hq => by
    have : q.1.2 ∈ hs := by rw [hhs, List.mem_toFinset]; exact List.mem_map_of_mem hq
    exact ⟨hs.min'_le _ this, hs.le_max' _ this⟩
  have hab : a ≤ b := hs.min'_le _ (hs.max'_mem hsne)
  let μ : Other (none : Option Z) → ℤ := fun _ => a
  let ν : Other (none : Option Z) → ℤ := fun _ => b
  let outI : List (Win none μ ν × Bool) :=
    L.attach.map fun q => (⟨(ltr q.1.1.1, q.1.1.2), hin q.1 q.2⟩, q.1.2)
  let e : Win none μ ν → Z × ℤ := fun q =>
    (Option.get q.1.1.1 (Option.ne_none_iff_isSome.mp q.1.1.2), q.1.2)
  have he : Function.Injective e := by
    rintro ⟨⟨⟨x, hx⟩, i⟩, h⟩ ⟨⟨⟨y, hy⟩, j⟩, h'⟩ hxy
    simp only [e, Prod.mk.injEq] at hxy
    obtain ⟨h1, rfl⟩ := hxy
    have : x = y := by
      rw [← Option.some_get (Option.ne_none_iff_isSome.mp hx),
        ← Option.some_get (Option.ne_none_iff_isSome.mp hy), h1]
    subst this
    rfl
  have houtL : outI.map (fun q => (e q.1, q.2)) = L := by
    simp only [outI, List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val L]
    rfl
  have hcr : IsCyclicallyReduced outI := by
    have := isCyclicallyReduced_map_iff e he outI
    rw [houtL] at this
    exact this.mp hL
  set rI : FreeGroup (Win none μ ν) := FreeGroup.mk outI with hrIdef
  have hrIw : rI.toWord = outI := by
    rw [hrIdef, FreeGroup.toWord_mk, hcr.isReduced.reduce_eq]
  have hrIcr : IsCyclicallyReduced rI.toWord := hrIw ▸ hcr
  have hrI : FreeGroup.map Subtype.val rI = (toSplit none r).left := by
    rw [hrIdef, FreeGroup.map.mk, hleft]
    congr 1
    simp only [outI, List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val L, List.map_map]
    rfl
  have hFS : ∀ z, Occurs rI z → FS rI z := fun z hz =>
    PresentedGroup.freiheitssatz rI hrIcr {x | x ≠ z} z (by simp) hz
  have hocc : ∀ (q) (hq : q ∈ L),
      Occurs rI (⟨(ltr q.1.1, q.1.2), hin q hq⟩ : Win none μ ν) := by
    intro q hq
    refine ⟨q.2, ?_⟩
    rw [hrIw]
    exact List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_attach _ _, rfl⟩
  obtain ⟨qt, hqt, hqtb⟩ := List.mem_map.mp (List.mem_toFinset.mp (hs.max'_mem hsne))
  obtain ⟨qb, hqb, hqba⟩ := List.mem_map.mp (List.mem_toFinset.mp (hs.min'_mem hsne))
  set zt : Win none μ ν := ⟨(ltr qt.1.1, qt.1.2), hin qt hqt⟩
  set zb : Win none μ ν := ⟨(ltr qb.1.1, qb.1.2), hin qb hqb⟩
  have hzt' : ¬ zt.1.2 < ν zt.1.1 := by
    change ¬ qt.1.2 < b
    rw [hqtb]; exact lt_irrefl _
  have hzb' : ¬ μ zb.1.1 < zb.1.2 := by
    change ¬ a < qb.1.2
    rw [hqba]; exact lt_irrefl _
  let φ := shiftPhi rI zt zb (hFS zt (hocc qt hqt)) (hFS zb (hocc qb hqb)) hzt' hzb'
  have hφ' := shiftPhi_of rI zt zb (hFS zt (hocc qt hqt)) (hFS zb (hocc qb hqb)) hzt' hzb'
  let E := magnusHNNEquiv rI φ hφ' (fun _ => a) (fun _ => le_rfl) (fun _ => hab) r hσ hrI
  refine ⟨Win none μ ν, inferInstance, finite_Win none a b, e, rI, he,
    fun z => ⟨⟨(ltr z, a), le_rfl, hab⟩, rfl⟩, hrIcr, by rw [hrIw]; exact houtL,
    baseToPresented rI r hσ hrI, ?_, fun q => ?_⟩
  · intro g g' hgg
    apply HNNExtension.of_injective (φ := φ)
    apply E.symm.injective
    have h1 : ∀ g, E.symm (HNNExtension.of g) = baseToPresented rI r hσ hrI g := fun g => by
      change hnnToPresented rI φ hφ' r hσ hrI (HNNExtension.of g) = _
      rw [hnnToPresented, HNNExtension.lift_of]
    rw [h1, h1, hgg]
  · rw [baseToPresented_of]
    have : some (e q).1 = q.1.1.1 := Option.some_get _
    rw [this]

section Embed

variable {X : Type} [DecidableEq X] (S : Set X) [DecidablePred (· ∈ S)] (w : X → ℤ)

-- Substitution by words in a new stable letter and the retained letters.
def sub : FreeGroup X →* FreeGroup (Option {x : X // x ∉ S}) :=
  FreeGroup.lift fun x => if hx : x ∈ S then FreeGroup.of none ^ w x
    else FreeGroup.of (some ⟨x, hx⟩) * FreeGroup.of none ^ w x

-- With total weight zero and only y removed, the split substitution is given by rewriting.
theorem toSplit_sub (y : X) (hy : y ∈ S) (L : List (X × Bool))
    (hS : ∀ q ∈ L, q.1 ∈ S → q.1 = y) (h0 : wt w L = 0) :
    toSplit none (sub S w (FreeGroup.mk L)) = SemidirectProduct.inl
      (FreeGroup.mk ((rew S w 0 L).map fun q => ((ltr q.1.1, q.1.2), q.2))) := by
  let γ₀ : FreeGroup ({x : X // x ∉ S} × ℤ) →* FreeGroup (Option {x : X // x ∉ S}) :=
    ((ofSplit none).comp SemidirectProduct.inl).comp
      (FreeGroup.map fun q => ((ltr q.1 : Other none), q.2))
  have hγ₀ : ∀ q, γ₀ (FreeGroup.of q) = FreeGroup.of none ^ q.2 * sub S w (FreeGroup.of q.1.1) *
      (FreeGroup.of none ^ (q.2 + w q.1))⁻¹ := by
    rintro ⟨⟨x, hx⟩, k⟩
    simp only [γ₀, MonoidHom.comp_apply, FreeGroup.map.of, ofSplit_inl_of, sub,
      FreeGroup.lift_apply_of, hx, dite_false, ltr]
    rw [zpow_add]
    group
  have h1 := rew_identity S w (sub S w) (fun h => FreeGroup.of none ^ h) y (fun h => by
    simp only [sub, FreeGroup.lift_apply_of, hy, dite_true]
    rw [← zpow_add]) γ₀ hγ₀ L hS 0
  rw [h0, add_zero, zpow_zero, mul_one, one_mul] at h1
  rw [← h1]
  simp only [γ₀, MonoidHom.comp_apply, toSplit_ofSplit_apply, FreeGroup.map.mk]

end Embed

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal.WindowEmbedding
