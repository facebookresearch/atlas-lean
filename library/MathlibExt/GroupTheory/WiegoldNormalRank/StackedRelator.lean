/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.ScoredDisk

/-!
# A stacked alternating relator cannot kill a letter

Use the matching of the minimum expression both to orient the genuine turns and to open the
surface. The weak comparisons at the extra marks do not count as segments. Each absolute
winding supplies two extrema on its original rim, while trivial piece circuits force the
complementary inequality. Since the exponents are nonzero, the bounds are incompatible.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Ribbon Monoid.Coprod

variable {A X : Type*} [Group A] [LinearOrder X]

/-- A nontrivial left-factor letter survives the quotient by a cyclically alternating relator
admitting a fixed point with pairwise distinct proper-prefix images. -/
public theorem stacked_letter_survives (w : List (Syllable A)) (hw : Phase false w false)
    (pos : 0 < w.length) (even : w.length % 2 = 0) (act : A ∗ A →* X ≃o X) (x : X)
    (fixed : follow act w x = x)
    (inj : Function.Injective (fun j : Fin w.length ↦ follow act (w.take j.val) x))
    (a : A) (ha : a ≠ 1) : inl a ∉ Subgroup.normalClosure {spellingValue w} := by
  intro mem
  obtain ⟨cs, path, _, product, _, minimal, arcs, fs, layout⟩ := minimal_named_layout w hw a ha mem
  let n := cs.length
  have hn : 0 < n := List.length_pos_iff.mpr (by
    intro eq
    rw [eq, List.map_nil, List.prod_nil] at product
    exact ha (inl_injective (product.symm.trans (map_one _).symm)))
  let k (i : Fin n) := (cs.get i).2.val
  have hk (i : Fin n) : k i ≠ 0 := (cs.get i).2.property
  let st (i : Fin n) := paddedStem (path (cs.get i).1)
  let ri (i : Fin n) := paddedRim w (k i)
  let s (i : Fin n) := (st i).length
  let r (i : Fin n) := (ri i).length
  let outer (i : Fin n) : A := if i.val = 0 then a⁻¹ else 1
  let lab := cutLabel outer st ri
  let h (j : Fin w.length) := follow act (w.take j.val) x
  let ix := traceIndex r k w.length pos
  let f := terminalAt s (r := r)
  have hs (i : Fin n) : 0 < s i := Nat.zero_lt_succ _
  have len (i : Fin n) : r i = (k i).natAbs * w.length + 1 := by
    by_cases neg : k i < 0 <;>
      simp [r, ri, paddedRim, neg, powerSpelling, List.length_flatten, reverseSpelling]
  have hr (i : Fin n) : 1 < r i := by
    rw [len]; exact Nat.succ_lt_succ (Nat.mul_pos (Int.natAbs_pos.mpr (hk i)) pos)
  change EarLayout lab (cutDarts s r) arcs fs at layout
  obtain ⟨m, inv, strict, opened⟩ := strict_open_matching w hw pos even a k st
    (fun i ↦ stem_phase _) hn hs minimal h inj arcs fs layout
  let H (o : Outside s r) := (borderNames s r o).elim (fun _ ↦ x)
    (fun z ↦ follow act ((ri z.1).take z.2.val) x)
  let L (o : Outside s r) := (syllableValue (lab o.val))⁻¹
  have rimH (i : Fin n) (j : Fin (r i)) : H (rimAt s r i j) = follow act ((ri i).take j.val) x := by
    simp [H, rimAt]
  have val (t : RimJunctures r) : H (f t) = h (ix t) :=
    (rimH _ _).trans (padded_prefix_height act fixed (k t.1) t.2.property t.2.val.isLt)
  have diff (t : RimJunctures r) : H (f t) ≠ H (f (m t)) := by rw [val, val]; exact strict t
  let c (t : RimJunctures r) := decide (H (f t) < H (f (m t)))
  let sg := rimSigns s r hr c
  have bit (t : RimJunctures r) : sg (f t) = c t := rimSigns_at s r hr c t
  have flip (t : RimJunctures r) : sg (f (m t)) ≠ sg (f t) := by
    rw [bit, bit]; simp only [c, inv t]
    rcases lt_or_gt_of_ne (diff t) with hlt | hgt
    · simp [hlt, hlt.not_gt]
    · simp [hgt, hgt.not_gt]
  have nonflat : wordValue L (outerFace s r) ≠ 1 := by
    have eq : wordValue L (outerFace s r) = inl a := by
      simpa only [wordValue, outsideCopy, List.map_map, Function.comp_def, patchLabel, L, lab,
        outer] using outer_face_value st ri a hn
    intro one
    exact ha (inl_injective ((eq.symm.trans one).trans (map_one _).symm))
  have step (i : Fin n) (j : Fin (r i)) : let d := rimAt s r i j
      act (L (borderOrder s r d)) (H (borderOrder s r d)) = H d := by
    intro d
    let prev := (finRotate (r i)).symm j
    have adv : borderOrder s r d = rimAt s r i prev := borderOrder_step s r (.inr ⟨i, j⟩)
    have letter : L (rimAt s r i prev) = (syllableValue ((ri i).get prev))⁻¹ := by
      simp only [L, rimAt, borderNames_rim]; rfl
    rw [adv, rimH, letter, show H d = _ from rimH i j]
    exact (follow_rotate act (padded_fixed act fixed (k i)) prev).trans
      (congrArg (fun z : Fin (r i) ↦ follow act ((ri i).take z.val) x)
        ((finRotate _).apply_symm_apply j))
  have disk := cut_rim_disk s r act hn hr L H nonflat step m diff
  have list : FaceList fs := ⟨layout.partition.symm.nodup (cutDarts_nodup ..),
    fun d ↦ layout.partition.mem_iff.mpr (mem_cutDarts _ _ d), fun g hg ↦ (layout.flat g hg).1⟩
  have upper := original_sign_bound (stemBands s r) arcs (borderList s r) (cutDarts s r).formPerm
    (borderOrder s r) lab fs list layout.successor layout.flat f (terminalAt_inj s r) m n opened sg
    flip (rimSigns_off s r hr c) disk
  have lower := signed_rim_changes pos s r hn k hk len h m strict sg (fun t ↦ by
    rw [bit]; simp only [c, val, ix])
  have degree : n ≤ ∑ i, (k i).natAbs := by
    have each := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun _ ↦ 1) (g := fun i ↦ (k i).natAbs) (fun i _ ↦ Int.natAbs_pos.mpr (hk i))
    simpa using each
  have impossible : 2 * n + 2 ≤ 2 * n :=
    (Nat.add_le_add_right ((Nat.mul_le_mul_left 2 degree).trans lower) 2).trans upper
  exact (Nat.not_succ_le_self (2 * n)) ((Nat.le_succ _).trans impossible)

end MathlibExt.GroupTheory.WiegoldNormalRank
