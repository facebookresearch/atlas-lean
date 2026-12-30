/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.DiskReduction
public import MathlibExt.GroupTheory.WiegoldNormalRank.RibbonBands
import MathlibExt.GroupTheory.WiegoldNormalRank.SewnPerimeters

/-!
# A finite polygon map for a cut-open disk

Give distinct dart names to boundary occurrences, even when their syllables agree. Removing a
monochromatic block removes a polygon. Conversely, reinserting that block splices a fresh cycle
into the perimeter permutation. Its face is new and one vertex cycle is joined to an existing
one. The Euler count below includes ambient darts not used by the perimeter as fixed points.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv Equiv.Perm MetaMathlibExt

variable {D : Type*} [DecidableEq D]

/-- Successor in each oriented polygon, acting identically off its darts. -/
@[expose] public def facePerm (fs : List (List D)) : Perm D := (fs.map List.formPerm).prod

/-- The face successor fixes every dart outside the listed circuits. -/
public theorem facePerm_outside (fs : List (List D)) {z : D} (h : z ∉ fs.flatten) :
    facePerm fs z = z := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.flatten_cons, List.mem_append, not_or] at h
    change f.formPerm (facePerm fs z) = z
    rw [ih h.2, List.formPerm_apply_of_notMem h.1]

private theorem rotate_append (u v : List D) (h : (u ++ v).Nodup) :
    (u ++ v).formPerm = (v ++ u).formPerm := by
  rw [← List.rotate_append_length_eq u v, List.formPerm_rotate _ h]

private theorem insert_count [Fintype D] (x y : D) (xs ys : List D) (p : Perm D)
    (hdisj : ∀ d ∈ x :: xs, d ∉ y :: ys) (hfix : ∀ d ∈ x :: xs, p d = d) :
    cycleQuotientCount (((x :: xs).formPerm * p)⁻¹ * ((x :: xs) ++ y :: ys).formPerm) + 1 =
      cycleQuotientCount (p⁻¹ * (y :: ys).formPerm) := by
  let B := (x :: xs).formPerm
  let R := (y :: ys).formPerm
  let U := (B * p)⁻¹
  have hxy : x ≠ y := fun h ↦ hdisj x List.mem_cons_self (h ▸ List.mem_cons_self)
  have hy : y ∉ x :: xs := fun h ↦ hdisj y h List.mem_cons_self
  have eq : ((x :: xs) ++ y :: ys).formPerm = swap x y * (B * R) := by
    rw [← split_perimeter x y xs ys hy, ← mul_assoc, swap_mul_self, one_mul]
  have veq : U * ((x :: xs) ++ y :: ys).formPerm = swap (U x) (U y) * (p⁻¹ * R) := by
    rw [eq, ← mul_assoc, mul_swap_eq_swap_mul, mul_assoc]
    congr 1
    dsimp [U]
    group
  have hx : B⁻¹ x ∈ x :: xs := List.formPerm_mem_iff_mem.mp (by simp [B])
  have ex : U x = B⁻¹ x := by
    change ((B * p)⁻¹) x = _
    rw [mul_inv_rev, Perm.mul_apply]
    exact p.symm_apply_eq.mpr (hfix _ hx).symm
  have fixed : (p⁻¹ * R) (U x) = U x := by
    rw [Perm.mul_apply, ex, show R (B⁻¹ x) = B⁻¹ x from List.formPerm_apply_of_notMem (hdisj _ hx)]
    exact p.symm_apply_eq.mpr (hfix _ hx).symm
  have hdiff : ¬(p⁻¹ * R).SameCycle (U x) (U y) := fun h ↦ hxy (U.injective (h.eq_of_left fixed))
  change cycleQuotientCount (U * _) + 1 = _
  rw [veq]
  exact cycleQuotientCount_swap_mul_of_not_sameCycle hdiff

variable [Fintype D]

private theorem insertion_step (b o : List D) (p : Perm D) (hb : b ≠ [])
    (hd : ∀ z ∈ b, z ∉ o) (hf : ∀ z ∈ b, p z = z) (h₀ : o = [] → p = 1) :
    cycleQuotientCount ((b.formPerm * p)⁻¹ * (b ++ o).formPerm) + 1 =
      cycleQuotientCount (p⁻¹ * o.formPerm) + (if o = [] then 1 else 0) := by
  cases b with
  | nil => contradiction
  | cons x xs =>
    cases o with
    | nil => simp [h₀ rfl]
    | cons y ys => simpa using insert_count x y xs ys p hd hf

/-- A single cut-open disk can be decomposed into genuine labelled polygon circuits. Every
occurrence lies on exactly one such circuit. The vertex permutation is the inverse polygon
successor composed with the boundary successor. Darts outside `l` contribute isolated fixed
points to that permutation; the formula is uniform in the chosen finite ambient dart type. -/
public theorem polygon_map_of_reduction {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]
    (lab : D → Σ i, M i) {L : List (Σ i, M i)} (hr : DiskReduction L) :
    ∀ (l : List D), l.Nodup → l.map lab = L → ∃ fs : List (List D),
      fs.flatten.Perm l ∧ (∀ f ∈ fs, f ≠ [] ∧ ∃ (i : ι) (w : List (M i)),
        f.map lab = w.map (Sigma.mk i) ∧ w.prod = 1) ∧
      cycleQuotientCount ((facePerm fs)⁻¹ * l.formPerm) + fs.length =
        Fintype.card D + (if l = [] then 0 else 1) := by
  induction hr with
  | nil =>
    intro l _ he
    obtain rfl : l = [] := by simpa using he
    exact ⟨[], List.Perm.refl _, by simp, by simp [facePerm, cycleQuotientCount_one]⟩
  | insert u v i w hne hw _ ih =>
    intro l hl he
    obtain ⟨s, t, rfl, hab, hv⟩ := List.map_eq_append_iff.mp he
    obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.mp hab
    have hbn : b ≠ [] := fun e ↦ hne (by simpa [e] using hb.symm)
    have hrn : (a ++ (b ++ t)).Nodup := by simpa only [List.append_assoc] using hl
    have hrot : (b ++ (t ++ a)).Nodup := by
      simpa only [List.append_assoc] using List.nodup_append_comm.mp hrn
    have hdis := List.nodup_append.mp hrot
    have hd : ∀ z ∈ b, z ∉ t ++ a := fun z hz hz' ↦ hdis.2.2 _ hz _ hz' rfl
    have ho : (a ++ t).Nodup := List.nodup_append_comm.mp hdis.2.1
    obtain ⟨fs, hp, hfaces, hE⟩ := ih (a ++ t) ho (by simp [ha, hv])
    refine ⟨b :: fs, ?_, ?_, ?_⟩
    · change (b ++ fs.flatten).Perm ((a ++ b) ++ t)
      exact (hp.append_left b).trans (by
        simpa only [List.append_assoc] using
          (List.perm_append_comm (l₁ := b) (l₂ := a)).append_right t)
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | h
      · exact ⟨hbn, i, w, hb, hw⟩
      · exact hfaces f h
    · have outside (z : D) (hz : z ∉ t ++ a) : facePerm fs z = z := by
        apply facePerm_outside
        intro h
        exact hz (by simpa [or_comm] using hp.mem_iff.mp h)
      have h₀ (e : t ++ a = []) : facePerm fs = 1 := by
        ext z
        exact outside z (by simp [e])
      have k := insertion_step b (t ++ a) (facePerm fs) hbn hd (fun z hz ↦ outside z (hd z hz)) h₀
      rw [← rotate_append a t ho] at k
      have eq : ((a ++ b) ++ t).formPerm = (b ++ (t ++ a)).formPerm := by
        simpa [List.append_assoc] using rotate_append a (b ++ t) hrn
      change cycleQuotientCount ((b.formPerm * facePerm fs)⁻¹ * ((a ++ b) ++ t).formPerm) +
        (fs.length + 1) = _
      rw [eq]
      have hfull : (a ++ b) ++ t ≠ [] := by simp [hbn]
      rw [ite_eq_right hfull]
      by_cases emp : a ++ t = []
      · have emp' : t ++ a = [] := by simpa [and_comm] using emp
        rw [ite_eq_left emp'] at k
        rw [ite_eq_left emp] at hE
        omega
      · have emp' : t ++ a ≠ [] := by simpa [and_comm] using emp
        simp only [ite_eq_right emp', ite_eq_right emp, add_zero] at k hE
        omega

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
