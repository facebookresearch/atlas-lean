/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes
public import MathlibExt.Combinatorics.Words.DeBruijnExtension
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Max
import MathlibExt.Combinatorics.Words.WordCounting

/-!
# Density of a local selection scheme on a circular de Bruijn sequence

A circular input has one window per residue. We count distinct selected residues, not
changes between successive selections: a non-forward scheme can return to a residue.
The linear statistic `ModMinimizer.particularDensity` instead stops at the last full window.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes

open Finset MetaMathlibExt.DeBruijnExtension MetaMathlibExt.UniversalHittingSet
open MetaMathlibExt.WordCounting (expect_comp_embedding)
open Domains.Biology.ComputationalBiology.ModMinimizer
open scoped BigOperators
open Fin.NatCast

variable {α : Type*} {w n : ℕ}

/-- The residue selected by a width-`w` scheme at a circular start `i`. Both the input
letters and the output position wrap around modulo the length of `v`. -/
def cyclicSelection (f : (Fin w → α) → Fin w) (v : List α) (i : Fin v.length) : Fin v.length :=
  haveI := i.neZero
  i + ((f (fun j ↦ v.get (i + (j.val : Fin v.length)))).val : Fin v.length)

/-- The fraction of distinct selected positions among all starts on a circular word. -/
noncomputable def cyclicParticularDensity (f : (Fin w → α) → Fin w) (v : List α) : ℝ :=
  ((Set.range (cyclicSelection f v)).ncard : ℝ) / v.length

section Circle

variable (v : List α) [NeZero v.length] (f : (Fin w → α) → Fin w)

private def readAt (m : ℕ) (i : Fin v.length) (j : Fin m) : α :=
  v.get (i + (j.val : Fin v.length))

private def offset (i : Fin v.length) : ℕ := (f (readAt v w i)).val

private lemma offset_lt (i : Fin v.length) : offset v f i < w := (f _).isLt

private lemma selected (i : Fin v.length) :
    cyclicSelection f v i = i + (offset v f i : Fin v.length) := rfl

private lemma subwindow (r : Fin v.length) (j : ℕ) (hj : j + w ≤ 2 * w - 1) :
    kmerAt (readAt v (2 * w - 1) r) j hj = readAt v w (r + (j : Fin v.length)) := by
  funext k
  simp only [kmerAt, readAt, Nat.cast_add, add_assoc]

-- The last start is the representative of its fiber exactly when it selects at the
-- largest offset in that fiber. No order on the circular starts is needed.
private lemma new_iff_max (hw : 0 < w) (r : Fin v.length) :
    readAt v (2 * w - 1) r ∈ newContexts f ↔
      ∀ t, cyclicSelection f v t = cyclicSelection f v (r + ((w - 1 : ℕ) : Fin v.length)) →
        offset v f t ≤ offset v f (r + ((w - 1 : ℕ) : Fin v.length)) := by
  let i := r + ((w - 1 : ℕ) : Fin v.length)
  have hi : offset v f i < w := offset_lt v f i
  have hs (j : ℕ) (hj : j < w - 1) :
      (f (kmerAt (readAt v (2 * w - 1) r) j (by omega))).val =
        offset v f (r + (j : Fin v.length)) := by rw [subwindow]; rfl
  have he : (f (kmerAt (readAt v (2 * w - 1) r) (w - 1) (by omega))).val = offset v f i := by
    rw [subwindow]; rfl
  change (∀ j (hj : j < w - 1), _ ≠ _) ↔
    ∀ t, cyclicSelection f v t = cyclicSelection f v i → offset v f t ≤ offset v f i
  constructor
  · intro hn t ht
    by_contra! hlt
    have htw := offset_lt v f t
    let j := offset v f i + (w - 1) - offset v f t
    have hj : j < w - 1 := by unfold j; omega
    have eq : j + offset v f t = w - 1 + offset v f i := by unfold j; omega
    have ht' : r + (j : Fin v.length) = t := by
      apply add_right_cancel (b := (offset v f t : Fin v.length))
      rw [add_assoc, ← Nat.cast_add, eq, Nat.cast_add, ← add_assoc,
        ← selected, ← selected, ht]
    apply hn j hj
    rw [he, hs j hj, ht']
    omega
  · intro hm j hj h
    rw [he, hs j hj] at h
    let t := r + (j : Fin v.length)
    have h' : j + offset v f t = w - 1 + offset v f i := by unfold t; omega
    have hsel : cyclicSelection f v t = cyclicSelection f v i := by
      rw [selected, selected]
      change r + (j : Fin v.length) + _ = r + ((w - 1 : ℕ) : Fin v.length) + _
      rw [add_assoc, add_assoc, ← Nat.cast_add, ← Nat.cast_add, h']
    have ht := hm t hsel
    omega

private theorem count_new (hw : 0 < w) :
    {r : Fin v.length | readAt v (2 * w - 1) r ∈ newContexts f}.ncard =
      (Set.range (cyclicSelection f v)).ncard := by
  classical
  let a : Fin v.length := ((w - 1 : ℕ) : Fin v.length)
  apply Set.BijOn.ncard_eq (f := fun r ↦ cyclicSelection f v (r + a))
  refine ⟨fun r _ ↦ ⟨r + a, rfl⟩, ?_, ?_⟩
  · intro r hr s hs h
    have h₁ := (new_iff_max v f hw r).mp hr (s + a) h.symm
    have h₂ := (new_iff_max v f hw s).mp hs (r + a) h
    have he : offset v f (r + a) = offset v f (s + a) := le_antisymm h₂ h₁
    change cyclicSelection f v (r + a) = cyclicSelection f v (s + a) at h
    rw [selected, selected, he] at h
    exact add_right_cancel (add_right_cancel h)
  · rintro _ ⟨i, rfl⟩
    let fiber := univ.filter fun t ↦ cyclicSelection f v t = cyclicSelection f v i
    obtain ⟨t, ht, hm⟩ := exists_max_image fiber (offset v f) ⟨i, by simp [fiber]⟩
    have he := (mem_filter.mp ht).2
    refine ⟨t - a, (new_iff_max v f hw _).mpr ?_, ?_⟩
    · change ∀ j, cyclicSelection f v j = cyclicSelection f v (t - a + a) →
        offset v f j ≤ offset v f (t - a + a)
      rw [sub_add_cancel]
      exact fun j hj ↦ hm _ (mem_filter.mpr ⟨mem_univ _, hj.trans he⟩)
    · simpa only [sub_add_cancel] using he

private lemma readAt_eq (i : Fin v.length) (m : ℕ) :
    List.ofFn (readAt v m i) = cyclicWindow v i.val m := by
  have hp : 0 < v.length := NeZero.pos _
  let g := fun j : ℕ ↦ v[(i.val + j) % v.length]'(Nat.mod_lt _ hp)
  have he : cyclicWindow v i.val m = (List.range m).map g := by
    apply List.filterMap_eq_map_iff_forall_eq_some.mpr
    exact fun _ _ ↦ List.getElem?_eq_getElem _
  rw [he]
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, readAt,
    List.get_eq_getElem, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod, g]

private theorem readAt_bijective [Fintype α] (hv : IsDeBruijn n v) :
    Function.Bijective (readAt v n) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, by simp [hv.1]⟩
  intro x
  obtain ⟨i, ⟨hi, he⟩, _⟩ := hv.2 (List.ofFn x) (by simp)
  exact ⟨⟨i, hi⟩, List.ofFn_injective ((readAt_eq v ⟨i, hi⟩ n).trans he)⟩

end Circle

/-- On every circular de Bruijn sequence of order at least `2 * w - 1` over an alphabet with
at least two letters, the fraction of distinct selected residues equals the relative size of
the new contexts, hence the uniform-string density. The scheme need not be forward.

Source: H. Zheng, C. Kingsford, G. Marçais, *Lower density selection schemes via small
universal hitting sets with short remaining path length*, Journal of Computational Biology
28(4) (2021), 395–409, Sections 2.1–2.2 and 3.1 (not read; unverified). -/
theorem cyclicParticularDensity_eq [Fintype α] (hσ : 2 ≤ Fintype.card α)
    (hw : 0 < w) (f : (Fin w → α) → Fin w) {v : List α}
    (hv : IsDeBruijn n v) (hn : 2 * w - 1 ≤ n) :
    cyclicParticularDensity f v = relativeSize (newContexts f) := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have : NeZero v.length := ⟨by rw [hv.1]; positivity⟩
  let e : Fin (2 * w - 1) ↪ Fin n := Fin.castLEEmb hn
  let P := fun c ↦ c ∈ newContexts f
  let g := fun c ↦ if P c then (1 : ℝ) else 0
  let s := {r : Fin v.length | P (readAt v (2 * w - 1) r)}
  calc
    _ = (s.ncard : ℝ) / v.length := by
      unfold cyclicParticularDensity
      rw [← count_new v f hw]
    _ = 𝔼 i : Fin v.length, g (readAt v (2 * w - 1) i) := by
      rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin]
      simp only [g, sum_boole]
      rw [← Set.ncard_coe_finset]
      simp [s]
    _ = 𝔼 x : Fin n → α, g (x ∘ e) :=
      Fintype.expect_bijective _ (readAt_bijective v hv) _ _ (fun _ ↦ rfl)
    _ = 𝔼 c : Fin (2 * w - 1) → α, g c := expect_comp_embedding e g
    _ = uniformProb (2 * w - 1) P := (uniformProb_eq_expect _ P).symm
    _ = _ := by rw [uniformProb, relativeSize, ← Nat.card_coe_set_eq]

end Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes
