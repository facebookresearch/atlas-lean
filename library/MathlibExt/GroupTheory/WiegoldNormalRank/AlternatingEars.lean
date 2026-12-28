/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Cycle
public import MathlibExt.GroupTheory.WiegoldNormalRank.CutOpenDisk

/-!
# Identity-labelled cuts in alternating disks

In a nonempty alternating null boundary some syllable is the identity. Isolate that syllable by
a neutral chord, then multiply its two neighbors in their common factor. This gives an inductive
certificate of neutral cuts, rather than prescribing the label of a diagonal in an arbitrary face.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

variable {A : Type*} [Group A]

/-- The alternating two-letter disk and its expansions by a neutral ear. Rotating a boundary
changes its chosen base dart but not the disk. -/
public inductive EarDisk : List (Syllable A) → Prop
  | pair (b : Bool) : EarDisk [⟨b, 1⟩, ⟨!b, 1⟩]
  | ear (b : Bool) (a c : A) (l : List (Syllable A)) (h : EarDisk (⟨b, a * c⟩ :: l)) :
      EarDisk (⟨b, a⟩ :: ⟨!b, 1⟩ :: ⟨b, c⟩ :: l)
  | rotate {l l' : List (Syllable A)} (h : l.IsRotated l') (hD : EarDisk l) : EarDisk l'

private theorem exists_unit (l : List (Syllable A)) (hn : l ≠ [])
    (hc : (l.map Sigma.fst).IsChain (· ≠ ·)) (h : spellingValue l = 1) : ∃ d ∈ l, d.2 = 1 := by
  classical
  by_contra! hu
  let w : Monoid.CoprodI.Word (fun _ : Bool ↦ A) :=
    ⟨l, hu, (List.isChain_map _).mp hc⟩
  have hred := diskReduction_of_coprod_eq_one l h
  have he : w.prod = Monoid.CoprodI.Word.empty.prod := diskReduction_iff.mp hred
  have hw : w = Monoid.CoprodI.Word.empty := Monoid.CoprodI.Word.equiv.symm.injective he
  exact hn (congrArg Monoid.CoprodI.Word.toList hw)

private theorem rotate_flat (u v : List (Syllable A)) (h : spellingValue (u ++ v) = 1) :
    spellingValue (v ++ u) = 1 := by
  have huv : spellingValue u * spellingValue v = 1 := by simpa [spellingValue] using h
  have hvu : spellingValue v * spellingValue u = 1 := by
    rw [eq_inv_of_mul_eq_one_right huv, inv_mul_cancel]
  simpa [spellingValue] using hvu

omit [Group A] in
private theorem same_rotation {l m : List (Syllable A)} (hr : l.IsRotated m)
    (hc : Cycle.Chain (α := Bool) (· ≠ ·) (l.map Sigma.fst)) :
    Cycle.Chain (α := Bool) (· ≠ ·) (m.map Sigma.fst) :=
  (Cycle.coe_eq_coe.mpr (hr.map Sigma.fst)) ▸ hc

private theorem pair_flat (s t : Bool) (z : A) (h : spellingValue [⟨s, 1⟩, ⟨t, z⟩] = 1) :
    z = 1 := by
  have h' : syllableValue ⟨t, z⟩ = 1 := by
    cases s <;> simpa [spellingValue, syllableValue] using h
  cases t
  · exact (map_eq_one_iff _ Monoid.Coprod.inl_injective).mp h'
  · exact (map_eq_one_iff _ Monoid.Coprod.inr_injective).mp h'

private theorem shorten_flat (s : Bool) (a b : A) (l : List (Syllable A))
    (h : spellingValue (⟨s, a⟩ :: ⟨!s, 1⟩ :: ⟨s, b⟩ :: l) = 1) :
    spellingValue (⟨s, a * b⟩ :: l) = 1 := by
  cases s <;> simpa [spellingValue, syllableValue, mul_assoc] using h

/-- A nonempty, cyclically alternating word that evaluates to one admits a decomposition by
neutral ears. At each cut the isolated, opposite-color syllable actually equals one. -/
public theorem earDisk_of_flat (l : List (Syllable A)) (hn : l ≠ [])
    (hc : Cycle.Chain (α := Bool) (· ≠ ·) (l.map Sigma.fst)) (hf : spellingValue l = 1) :
    EarDisk l := by
  induction l using (measure (List.length (α := Syllable A))).wf.induction with
  | h l ih =>
    have shorter (m : List (Syllable A)) (hm : m.length < l.length) := ih m hm
    have chain : (l.map Sigma.fst).IsChain (· ≠ ·) := by
      obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hn
      exact (List.isChain_append.mp (show ((x.1 :: xs.map Sigma.fst) ++ [x.1]).IsChain (· ≠ ·)
        from hc)).1
    obtain ⟨⟨s, g⟩, hm, rfl⟩ := exists_unit l hn chain hf
    let z : Syllable A := ⟨s, 1⟩
    obtain ⟨u, v, hlu⟩ := List.append_of_mem hm
    have hrot : l.IsRotated (z :: (v ++ u)) := hlu ▸ List.isRotated_append
    have hflat : spellingValue (z :: (v ++ u)) = 1 := rotate_flat u (z :: v) (hlu ▸ hf)
    have cc := same_rotation hrot hc
    apply EarDisk.rotate hrot.symm
    generalize hv : v ++ u = vs at cc hflat ⊢
    have hlength : l.length = vs.length + 1 := by rw [← hv]; simpa [hlu] using hrot.perm.length_eq
    cases vs with
    | nil => simp at cc
    | cons d ds =>
      obtain ⟨t, b⟩ := d
      rcases List.eq_nil_or_concat ds with rfl | ⟨mid, ⟨j, a⟩, hd⟩
      · have hst : s ≠ t := (List.isChain_cons_cons.mp (show [s, t, s].IsChain (· ≠ ·) from cc)).1
        obtain rfl : t = !s := Bool.eq_not_of_ne hst.symm
        obtain rfl : b = 1 := pair_flat _ _ _ hflat
        exact .pair s
      · rw [List.concat_eq_append] at hd
        subst ds
        let target : Syllable A := ⟨j, a⟩
        let pre : List (Syllable A) := z :: ⟨t, b⟩ :: mid
        have rot : (pre ++ [target]).IsRotated (target :: pre) := List.isRotated_append
        have hc' := same_rotation rot cc
        have hf' := rotate_flat pre [target] hflat
        apply EarDisk.rotate rot.symm
        change EarDisk (⟨j, a⟩ :: ⟨s, 1⟩ :: ⟨t, b⟩ :: mid)
        have hch : (j :: s :: t :: (mid.map Sigma.fst ++ [j])).IsChain (· ≠ ·) := hc'
        obtain ⟨hjs, hs'⟩ := List.isChain_cons_cons.mp hch
        obtain ⟨hst, htail⟩ := List.isChain_cons_cons.mp hs'
        obtain rfl : s = !j := Bool.eq_not_of_ne hjs.symm
        have ht : t = j := by simpa using Bool.eq_not_of_ne hst.symm
        subst t
        apply EarDisk.ear
        apply shorter (⟨j, a * b⟩ :: mid) (by simp at hlength ⊢; omega) (List.cons_ne_nil _ _)
        · exact htail
        · exact shorten_flat j a b mid hf'

end MathlibExt.GroupTheory.WiegoldNormalRank
