/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.CoordinateExt
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Nonvanishing in the degree of a family of independent integral coordinates

Start with a nonzero constant map into iterated two-sided sequences. Remove
one sequence coordinate at a time using its connecting homomorphism. Independent
unit translations fix every coordinate not yet removed, so each step preserves
nonvanishing. At the end both arguments of Ext are the trivial integers.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ThompsonHomology

universe w

variable {G : Type} [CommGroup G] {m : ℕ}

private abbrev coord (f : G →* (Fin m → Multiplicative ℤ)) (i : Fin m) : G →* Multiplicative ℤ :=
  (Pi.evalMonoidHom _ i).comp f

private def tower (f : G →* (Fin m → Multiplicative ℤ)) : List (Fin m) → Rep.{0} ℤ G
  | [] => Rep.trivial ℤ G ℤ
  | i :: l => sequenceRep (coord f i) (tower f l)

private def mark (f : G →* (Fin m → Multiplicative ℤ)) :
    (l : List (Fin m)) → (Rep.trivial ℤ G ℤ ⟶ tower f l)
  | [] => 𝟙 _
  | i :: l => mark f l ≫ constants (coord f i) (tower f l)

private theorem mark_ne_zero (f : G →* (Fin m → Multiplicative ℤ)) (l : List (Fin m)) :
    (mark f l).hom (1 : ℤ) ≠ 0 := by
  induction l with
  | nil => exact (one_ne_zero : (1 : ℤ) ≠ 0)
  | cons i l ih => exact fun e ↦ ih (congrFun e (0 : ℤ))

private theorem fixes_tower (f : G →* (Fin m → Multiplicative ℤ)) (z : G) (l : List (Fin m))
    (h : ∀ i ∈ l, f z i = 1) : ∀ x, (tower f l).ρ z x = x := by
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.forall_mem_cons.mp h
    intro x
    funext t
    change (tower f l).ρ z (x (t + (f z i).toAdd)) = x t
    rw [hi, toAdd_one, add_zero, ih ht]

private theorem peel [HasExt.{w} (Rep.{0} ℤ G)] (f : G →* (Fin m → Multiplicative ℤ))
    (hf : Function.Surjective f) {l : List (Fin m)} (hl : l.Nodup) (n : ℕ)
    (e : Ext.{w} (Rep.trivial ℤ G ℤ) (tower f l) n) (he : e ≠ 0) :
    ∃ y : Ext.{w} (Rep.trivial ℤ G ℤ) (Rep.trivial ℤ G ℤ) (n + l.length), y ≠ 0 := by
  induction l generalizing n with
  | nil => exact ⟨e, he⟩
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    obtain ⟨z, hz⟩ := hf (Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ)))
    have hc : ((coord f i) z).toAdd = 1 := by change (f z i).toAdd = 1; simp [hz]
    have hfix := fixes_tower f z l (fun j hj ↦ by simp [hz, Pi.mulSingle_eq_of_ne
      (show j ≠ i by rintro rfl; exact hi hj)])
    obtain ⟨v, hv⟩ := coordinate_connecting_ne_zero (coord f i) (tower f l) z hc hfix e he
    rw [List.length_cons, show n + (l.length + 1) = n + 1 + l.length by omega]
    exact ih ht (n + 1) v hv

/-- Independent integer coordinates of an abelian group give a nonzero class in their degree. -/
theorem exists_top_ext [HasExt.{w} (Rep.{0} ℤ G)] (f : G →* (Fin m → Multiplicative ℤ))
    (hf : Function.Surjective f) :
    ∃ y : Ext.{w} (Rep.trivial ℤ G ℤ) (Rep.trivial ℤ G ℤ) m, y ≠ 0 := by
  let l := List.finRange m
  have hm : Ext.mk₀.{w} (mark f l) ≠ 0 := by
    intro e
    have heq : mark f l = 0 := (Ext.mk₀_bijective _ _).1 (e.trans (Ext.mk₀_zero _ _).symm)
    exact mark_ne_zero f l (congrArg (fun g ↦ (Rep.Hom.hom g) (1 : ℤ)) heq)
  have hn : 0 + l.length = m := by simp [l]
  have h := peel f hf (List.nodup_finRange m) 0 (Ext.mk₀ (mark f l)) hm
  change ∃ y : Ext.{w} (Rep.trivial ℤ G ℤ) (Rep.trivial ℤ G ℤ) (0 + l.length), y ≠ 0 at h
  rw [hn] at h
  exact h

/-- If an abelian group `G` surjects onto `ℤ^m`, its trivial integral representation has
projective dimension at least `m`. -/
theorem not_dimension_lt_rank (f : G →* (Fin m → Multiplicative ℤ))
    (hf : Function.Surjective f) : ¬ HasProjectiveDimensionLT (Rep.trivial ℤ G ℤ) m := by
  let extInstance : HasExt.{1} (Rep.{0} ℤ G) := HasExt.standard _
  intro h
  obtain ⟨y, hy⟩ := exists_top_ext.{1} f hf
  exact hy (y.eq_zero_of_hasProjectiveDimensionLT m (le_refl m))

end ThompsonHomology
