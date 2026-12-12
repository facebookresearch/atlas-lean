/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Coset.Card

/-! # Permutations induced on distinguished points of a relational structure -/

@[expose] public section

namespace Equiv.Perm

/-- For a binary relation `R` on `V` and a family `ι : L → V`, the induced group consists
of permutations `p` of `L` for which some permutation `g` of `V` preserves and reflects `R`
and satisfies `g (ι i) = ι (p i)` at every index. No finiteness or injectivity is required.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 280,
https://ajc.maths.uq.edu.au/v81.p257 (the group of induced leaf permutations);
the relation-theoretic generalization is derived here. -/
def inducedOn {L V : Type*} (R : V → V → Prop) (ι : L → V) : Subgroup (Equiv.Perm L) where
  carrier := {p | ∃ g : Equiv.Perm V, (∀ a b, R (g a) (g b) ↔ R a b) ∧
    ∀ i, g (ι i) = ι (p i)}
  one_mem' := ⟨1, fun _ _ => Iff.rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro p q ⟨g, hg, hgi⟩ ⟨h, hh, hhi⟩
    exact ⟨g * h, fun a b => (hg (h a) (h b)).trans (hh a b), fun i => by
      change g (h (ι i)) = ι (p (q i))
      rw [hhi, hgi]⟩
  inv_mem' := by
    rintro p ⟨g, hg, hi⟩
    refine ⟨g.symm, fun a b => ?_, fun i => ?_⟩
    · simpa only [Equiv.apply_symm_apply] using (hg (g.symm a) (g.symm b)).symm
    · change g.symm (ι i) = ι (p.symm i)
      apply g.injective
      rw [Equiv.apply_symm_apply, hi, Equiv.apply_symm_apply]

/-- For a finite type `L` of labels, any relation `R` on `V`, and a family `ι : L → V`,
the number of left cosets of the group of induced permutations times the order of that
group is `|L|!`. When `ι` identifies the distinguished points, a bijective labeling from
points to labels is a permutation of `L`, and precisely the labelings in one left coset
are isomorphic: precomposition with an induced permutation renames the points.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 280,
https://ajc.maths.uq.edu.au/v81.p257 (orbit count before Theorem A.1); Lagrange's theorem. -/
theorem card_labellings_mul_card_inducedOn {L V : Type*} [Fintype L]
    (R : V → V → Prop) (ι : L → V) :
    Nat.card ((Equiv.Perm L) ⧸ inducedOn R ι) * Nat.card (inducedOn R ι) =
      (Fintype.card L).factorial := by
  classical
  rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup, Nat.card_eq_fintype_card,
    Fintype.card_perm]

end Equiv.Perm
