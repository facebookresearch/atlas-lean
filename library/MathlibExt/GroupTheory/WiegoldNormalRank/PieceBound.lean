/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.GenusZero

/-!
# Bounding the Euler contribution of one connected cut piece

The capped Euler inequality shows that a connected piece with boundary has nonpositive Euler
characteristic unless there is exactly one boundary and the cap is spherical. In that remaining
case the boundary word is trivial. No individual circuit of a multiply bordered piece is
asserted flat, and no sign information about such a circuit is used.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv.Perm MetaMathlibExt

variable {D G : Type*} [Fintype D] [Nonempty D] [DecidableEq D] [Group G]

private theorem component_bound (fs : List (List D)) (hf : FaceList fs) (es : List (Band D))
    (hc : (sew (disks (facePerm fs)) es).cc = ⊤) :
    cycleQuotientCount (pairing es * facePerm fs) + fs.length ≤ es.length + 2 := by
  let p := facePerm fs
  obtain ⟨idFace, hin, hi⟩ := hf.identifiers
  have heq : SameCycle.setoid p ≤ Setoid.ker idFace := sameCycle_setoid_le_iff.mpr
    (fun d ↦ (hi d).symm)
  let proj := Quotient.lift idFace (fun _ _ h ↦ heq h)
  have surj : Function.Surjective proj := fun i ↦ by
    obtain ⟨d, rfl⟩ := hin i; exact ⟨Quotient.mk _ d, rfl⟩
  have lower := Nat.card_le_card_of_surjective proj surj
  change Nat.card (Fin fs.length) ≤ cycleQuotientCount p at lower
  rw [Nat.card_fin] at lower
  have card : Nat.card (Quotient (sew (disks p) es).cc) = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    exact ⟨⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ Quotient.sound (hc ▸ trivial)⟩,
      ⟨Quotient.mk _ (Classical.arbitrary D)⟩⟩
  have e := euler_of_bands p es
  rw [card, Nat.cast_one, mul_one, sew_next] at e
  simp only [disks] at e
  change cycleQuotientCount (pairing es * p) + fs.length ≤ es.length + 2
  omega

/-- Positive Euler contribution forces one flat boundary. In particular a piece whose sole
boundary is the nonidentity distinguished boundary cannot have positive Euler contribution. -/
public theorem positive_piece_flat (inside outside : List (List D)) (hb : outside ≠ [])
    (es : List (Band D)) (lab : D → G) (hf : FaceList (inside ++ outside)) (hd : Separate es)
    (hp : ∀ e ∈ es, lab e.val.1 * lab e.val.2 = 1)
    (hg : ∀ d, (∀ e ∈ es, d ∉ ends e) → lab d = 1)
    (hc : (sew (disks (facePerm (inside ++ outside))) es).cc = ⊤)
    (flat : ∀ f ∈ inside, wordValue lab f = 1)
    (pos : es.length <
      cycleQuotientCount (pairing es * facePerm (inside ++ outside)) + inside.length) :
    ∃ f, outside = [f] ∧ wordValue lab f = 1 ∧
      cycleQuotientCount (pairing es * facePerm (inside ++ outside)) + inside.length =
        es.length + 1 := by
  obtain ⟨f, fs, rfl⟩ := List.exists_cons_of_ne_nil hb
  have e := component_bound _ hf _ hc
  simp only [List.length_append, List.length_cons] at e
  have len : fs.length = 0 := by omega
  obtain rfl := List.length_eq_zero_iff.mp len
  have eq : cycleQuotientCount (pairing es * facePerm (inside ++ [f])) + inside.length =
      es.length + 1 := by
    simp only [List.length_nil] at e; omega
  have he := genus_zero_boundary_product inside f [] es lab hf hd hp hg hc (by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega) flat
  have empty {g : G} (hh : ConjProduct [] g) : g = 1 := by cases hh; rfl
  exact ⟨f, rfl, inv_eq_one.mp (empty he), eq⟩

/-- To bound twice the Euler contribution, the disk sign estimate is needed *only* for a sole
flat boundary. The unrestricted case of multiple boundaries costs no signs. -/
public theorem piece_sign_bound (inside outside : List (List D)) (hb : outside ≠ [])
    (es : List (Band D)) (lab : D → G) (hf : FaceList (inside ++ outside)) (hd : Separate es)
    (hp : ∀ e ∈ es, lab e.val.1 * lab e.val.2 = 1)
    (hg : ∀ d, (∀ e ∈ es, d ∉ ends e) → lab d = 1)
    (hc : (sew (disks (facePerm (inside ++ outside))) es).cc = ⊤)
    (flat : ∀ f ∈ inside, wordValue lab f = 1) (sc : List D → ℕ)
    (disk : ∀ f, outside = [f] → wordValue lab f = 1 → 2 ≤ sc f) :
    2 * (cycleQuotientCount (pairing es * facePerm (inside ++ outside)) + inside.length) ≤
      2 * es.length + (outside.map sc).sum := by
  by_cases pos : es.length <
      cycleQuotientCount (pairing es * facePerm (inside ++ outside)) + inside.length
  · obtain ⟨f, hf', word, val⟩ :=
      positive_piece_flat inside outside hb es lab hf hd hp hg hc flat pos
    have bound := disk f hf' word
    rw [val, hf']; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · omega

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
