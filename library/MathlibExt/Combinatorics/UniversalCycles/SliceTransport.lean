/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

/-!
# Permutations transporting a root inside one two-color slice
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem matching_cells {W J : Type*} [Fintype W] [DecidableEq J] (c d : W → J)
    (eq : ∀ j, (Finset.univ.filter (c · = j)).card = (Finset.univ.filter (d · = j)).card) :
    ∃ π : Equiv.Perm W, ∀ x, d (π x) = c x := by
  classical
  let L (j) := Finset.univ.filter (c · = j)
  let R (j) := Finset.univ.filter (d · = j)
  let E (j) : ↥(L j) ≃ ↥(R j) := Finset.equivOfCardEq (eq j)
  let inj (x : W) : ↥(L (c x)) := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  let f (x) := (E (c x) (inj x)).val
  have cell (x) : d (f x) = c x := (Finset.mem_filter.mp (E (c x) (inj x)).property).2
  have one : Function.Injective f := by
    intro x y h
    have same := (cell x).symm.trans ((congrArg d h).trans (cell y))
    let x' : ↥(L (c y)) := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩⟩
    have remap (j) (hx : c x = j) :
        (E j ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩).val = f x := by
      subst j; rfl
    exact congrArg Subtype.val ((E (c y)).injective (show E (c y) x' = E (c y) (inj y) from
      Subtype.ext ((remap _ same).trans h)))
  refine ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp one),cell⟩

/-- **Transport between arbitrary roots of one slice.** Let $e,f$ be equally large sets
with equal numbers of letters in $A$ on a finite alphabet. Some permutation preserves
membership in $A$ at every letter and takes $e$ exactly onto $f$. This includes roots
lying entirely on either side and the empty root.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: symmetry of partite roots; finite transport)][glockKuhnLoOsthus2023]. -/
public theorem slice_root_transport {W : Type*} [Finite W] [DecidableEq W] (A e f : Finset W)
    (shape : e.card = f.card) (color : (e ∩ A).card = (f ∩ A).card) :
    ∃ π : Equiv.Perm W, (∀ x, π x ∈ A ↔ x ∈ A) ∧ e.image π = f := by
  classical
  let fw := Fintype.ofFinite W
  let key (s : Finset W) (x : W) := (decide (x ∈ A),decide (x ∈ s))
  have each (s : Finset W) (u v : Bool) : (Finset.univ.filter (key s · = (u,v))) =
      if u then (if v then s ∩ A else A \ s) else (if v then s \ A else Finset.univ \ (s ∪ A)) := by
    ext x; cases u <;> cases v <;> simp [key] <;> tauto
  have c1 := Finset.card_sdiff_add_card_inter A e
  have c2 := Finset.card_sdiff_add_card_inter A f
  rw [Finset.inter_comm A e] at c1; rw [Finset.inter_comm A f] at c2
  have d1 := Finset.card_sdiff_add_card_inter e A
  have d2 := Finset.card_sdiff_add_card_inter f A
  have u1 := Finset.card_union_add_card_inter e A
  have u2 := Finset.card_union_add_card_inter f A
  obtain ⟨π,keep⟩ := matching_cells (key e) (key f) (fun ⟨u,v⟩ ↦ by
    rw [each,each]; cases u <;> cases v <;> simp only [Bool.false_eq_true,↓reduceIte,
      Finset.card_sdiff_of_subset (Finset.subset_univ _)] <;> omega)
  have ca (x) := congrArg Prod.fst (keep x)
  have cb (x) := congrArg Prod.snd (keep x)
  have left (x) : π x ∈ A ↔ x ∈ A := by simpa [key] using ca x
  have right (x) : π x ∈ f ↔ x ∈ e := by simpa [key] using cb x
  refine ⟨π,left,?_⟩; ext y; obtain ⟨x,rfl⟩ := π.surjective y
  constructor
  · intro h; obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp h; exact (right x).mpr (π.injective eq ▸ hw)
  · intro h; exact Finset.mem_image_of_mem π ((right x).mp h)

end MathlibExt.Combinatorics.UniversalCycles
