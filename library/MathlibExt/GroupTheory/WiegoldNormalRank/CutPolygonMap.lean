/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.CutOpenDisk
public import MathlibExt.GroupTheory.WiegoldNormalRank.DiskMap

/-!
# A labelled polygon map from a minimal normal-closure expression

Each boundary occurrence is named by its position, not by its group value. This keeps repeated
letters in the conjugator, the inverse conjugator, and different relator boundaries distinct.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Monoid.Coprod MetaMathlibExt

variable {A : Type*} [Group A]

/-- Polygon data on the occurrences of a particular spelling, with its vertex-cycle count. -/
@[expose] public def HasCutPolygonMap (l : List (Syllable A)) : Prop :=
  ∃ fs : List (List (Fin l.length)), fs.flatten.Perm (List.finRange l.length) ∧
    (∀ f ∈ fs, f ≠ [] ∧ ∃ (i : Bool) (w : List A), f.map l.get = w.map (Sigma.mk i) ∧ w.prod = 1) ∧
    cycleQuotientCount ((Ribbon.facePerm fs)⁻¹ * (List.finRange l.length).formPerm) + fs.length =
      l.length + (if l = [] then 0 else 1)

/-- A disk reduction produces polygon circuits on the original spelling positions. -/
public theorem cutPolygonMap_of_reduction {l : List (Syllable A)} (h : DiskReduction l) :
    HasCutPolygonMap l := by
  classical
  obtain ⟨fs, hp, hfaces, he⟩ := Ribbon.polygon_map_of_reduction l.get h (List.finRange l.length)
    (List.nodup_finRange _) (by simp)
  refine ⟨fs, hp, hfaces, ?_⟩
  simpa using he

/-- The cut-open polygon map, the length minimum, and the absolute-degree bound refer to the
same choice of conjugators and the same original relator. -/
public theorem minimal_cut_polygon_map (w : List (Syllable A)) (a : A)
    (ha : inl a ∈ Subgroup.normalClosure {spellingValue w}) :
    ∃ (cs : List (ConjugateFactor (A ∗ A))) (path : A ∗ A → List (Syllable A)),
      (∀ t, spellingValue (path t) = t) ∧ (cs.map (factorValue (spellingValue w))).prod = inl a ∧
      cs.length ≤ (cs.map fun c ↦ c.2.val.natAbs).sum ∧
      (∀ ds : List (ConjugateFactor (A ∗ A)),
        (ds.map (factorValue (spellingValue w))).prod = inl a → cs.length ≤ ds.length) ∧
      HasCutPolygonMap (⟨false, a⁻¹⟩ :: cs.flatMap (cutSpelling w path)) := by
  obtain ⟨cs, path, hs, he, hd, hm, hh⟩ := minimal_cut_open_disk w a ha
  exact ⟨cs, path, hs, he, hd, hm, cutPolygonMap_of_reduction hh⟩

end MathlibExt.GroupTheory.WiegoldNormalRank
