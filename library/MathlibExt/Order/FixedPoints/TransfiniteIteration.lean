/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Fixed points on a powerset by transfinite iteration

Let `f` be a monotone map on the subsets of a type `S`. Iterating `f` from the empty set through
the ordinals, with unions at limit ordinals, gives an increasing family of sets whose union over
the ordinals below the successor cardinal of `#S` is the least fixed point of `f`; iterating `f`
from the whole of `S`, with intersections at limit ordinals, gives a decreasing family whose
intersection over the same ordinals is the greatest fixed point. Mathlib's
`OrdinalApprox.lfpApprox_ord_eq_lfp` bounds the number of steps on any complete lattice by the
successor cardinal of the lattice's cardinality, which is `2 ^ #S` for the subsets of `S`; on a
powerset the successor cardinal of `#S` suffices.

## Main results

* `OrderHom.lfp_eq_biUnion_and_gfp_eq_biInter`: for any families of sets that satisfy the
  recursion equations of the iterates of `f` from `∅` and from `Set.univ`, the least fixed point of
  `f` is the union of the first family, and the greatest fixed point the intersection of the second,
  over the ordinals below `(Order.succ #S).ord`.

## Implementation notes

The iterates are not defined here: the theorem takes any families of sets that satisfy their
recursion equations. Such families are unique, and Mathlib's `OrdinalApprox.lfpApprox f ⊥` and
`OrdinalApprox.gfpApprox f ⊤` are ones; the proof identifies the families with them. The iteration
stops below the successor cardinal of `#S` because, while it has not stopped, each step adds a new
member of `S` (or removes one), and `Cardinal.not_injective_limitation_set` rules out an injection
of the ordinals below that cardinal into `S`.

## References

* [J. Bradfield and C. Stirling, *Modal mu-calculi* (§3.2, pp. 6–7 of the authors' preprint of
  15 November 2005) (not read; unverified)][bradfield2005modalmucalculi]
-/

@[expose] public section

open Cardinal Order OrdinalApprox

universe u

namespace OrderHom

variable {S : Type u}

-- A family of sets that satisfies the recursion equations of the iterates of `f` from `∅` is
-- `lfpApprox f ⊥`.
private theorem eq_lfpApprox_of_iterates (f : Set S →o Set S) (it : Ordinal.{u} → Set S)
    (h0 : it 0 = ∅) (hsucc : ∀ a, it (a + 1) = f (it a))
    (hlim : ∀ a, IsSuccLimit a → it a = ⋃ b < a, it b) (a : Ordinal.{u}) :
    it a = lfpApprox f ⊥ a := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [h0, lfpApprox_zero]; rfl
  | add_one a ih => rw [hsucc, lfpApprox_add_one f bot_le, ih]
  | limit a ha ih =>
    rw [hlim a ha, lfpApprox_of_isSuccLimit f ha]
    ext x
    simp only [Set.mem_iUnion, Set.iSup_eq_iUnion, Subtype.exists, Set.mem_Iio, exists_prop]
    exact exists_congr fun b => and_congr_right fun hb => by rw [ih b hb]

-- A family of sets that satisfies the recursion equations of the iterates of `f` from
-- `Set.univ` is `gfpApprox f ⊤`.
private theorem eq_gfpApprox_of_iterates (f : Set S →o Set S) (jt : Ordinal.{u} → Set S)
    (h0 : jt 0 = Set.univ) (hsucc : ∀ a, jt (a + 1) = f (jt a))
    (hlim : ∀ a, IsSuccLimit a → jt a = ⋂ b < a, jt b) (a : Ordinal.{u}) :
    jt a = gfpApprox f ⊤ a := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [h0, gfpApprox_zero]; rfl
  | add_one a ih => rw [hsucc, gfpApprox_add_one f le_top, ih]
  | limit a ha ih =>
    rw [hlim a ha, gfpApprox_of_isSuccLimit f ha]
    ext x
    simp only [Set.mem_iInter, Set.iInf_eq_iInter, Subtype.forall, Set.mem_Iio]
    exact forall_congr' fun b => forall_congr' fun hb => by rw [ih b hb]

-- The iterates of `f` from `∅` stop growing at some ordinal below the successor cardinal of
-- `#S`.
private theorem exists_lfpApprox_add_one_eq (f : Set S →o Set S) :
    ∃ a < (succ #S).ord, lfpApprox f ⊥ (a + 1) = lfpApprox f ⊥ a := by
  by_contra h
  simp only [not_exists, not_and] at h
  have hnew : ∀ a < (succ #S).ord, (lfpApprox f ⊥ (a + 1) \ lfpApprox f ⊥ a).Nonempty :=
    fun a ha => Set.sdiff_nonempty.mpr fun hsub =>
      h a ha (hsub.antisymm (lfpApprox_mono_right f (lt_add_one a).le))
  have hκ : (0 : Ordinal) < (succ #S).ord := ord_pos.mpr (succ_pos _)
  have : Nonempty S := ⟨(hnew 0 hκ).some⟩
  classical
  let g : Ordinal.{u} → S := fun a =>
    if ha : a < (succ #S).ord then (hnew a ha).some else Classical.arbitrary S
  have hg : ∀ a (ha : a < (succ #S).ord),
      g a ∈ lfpApprox f ⊥ (a + 1) ∧ g a ∉ lfpApprox f ⊥ a := fun a ha => by
    simp only [g, ha, ↓reduceDIte]
    exact (hnew a ha).some_mem
  -- A member added at step `a` lies in every later iterate, so it differs from the member added
  -- at any later step.
  have hne : ∀ a b, a < (succ #S).ord → b < (succ #S).ord → a < b → g a ≠ g b :=
    fun a b ha hb hab hgab =>
      (hg b hb).2 (hgab ▸ lfpApprox_mono_right f (add_one_le_of_lt hab) (hg a ha).1)
  refine Cardinal.not_injective_limitation_set g fun a ha b hb hgab => ?_
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd hgab (hne a b ha hb hab)
  · exact hab
  · exact absurd hgab.symm (hne b a hb ha hab)

-- The iterates of `f` from `Set.univ` stop shrinking at some ordinal below the successor
-- cardinal of `#S`.
private theorem exists_gfpApprox_add_one_eq (f : Set S →o Set S) :
    ∃ a < (succ #S).ord, gfpApprox f ⊤ (a + 1) = gfpApprox f ⊤ a := by
  by_contra h
  simp only [not_exists, not_and] at h
  have hgone : ∀ a < (succ #S).ord, (gfpApprox f ⊤ a \ gfpApprox f ⊤ (a + 1)).Nonempty :=
    fun a ha => Set.sdiff_nonempty.mpr fun hsub =>
      h a ha ((gfpApprox_anti_right f (lt_add_one a).le).antisymm hsub)
  have hκ : (0 : Ordinal) < (succ #S).ord := ord_pos.mpr (succ_pos _)
  have : Nonempty S := ⟨(hgone 0 hκ).some⟩
  classical
  let g : Ordinal.{u} → S := fun a =>
    if ha : a < (succ #S).ord then (hgone a ha).some else Classical.arbitrary S
  have hg : ∀ a (ha : a < (succ #S).ord),
      g a ∈ gfpApprox f ⊤ a ∧ g a ∉ gfpApprox f ⊤ (a + 1) := fun a ha => by
    simp only [g, ha, ↓reduceDIte]
    exact (hgone a ha).some_mem
  -- A member removed at step `a` lies in no later iterate, so it differs from the member removed
  -- at any later step.
  have hne : ∀ a b, a < (succ #S).ord → b < (succ #S).ord → a < b → g a ≠ g b :=
    fun a b ha hb hab hgab =>
      (hg a ha).2 (hgab ▸ gfpApprox_anti_right f (add_one_le_of_lt hab) (hg b hb).1)
  refine Cardinal.not_injective_limitation_set g fun a ha b hb hgab => ?_
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd hgab (hne a b ha hb hab)
  · exact hab
  · exact absurd hgab.symm (hne b a hb ha hab)

/-- **Fixed points of a monotone map on a powerset are reached by transfinite iteration.** Let
`S` be a type and let `f` be a map from sets of members of `S` to sets of members of `S` that is
monotone for inclusion: $f(A) \subseteq f(B)$ whenever $A \subseteq B$. Let $(f^\alpha(\emptyset))$
and $(f^\alpha(S))$, indexed by the ordinals $\alpha$, be families of sets that satisfy the
recursion equations of the iterates of $f$ from $\emptyset$ and from $S$:
$f^0(\emptyset) = \emptyset$, $f^{\alpha+1}(\emptyset) = f(f^\alpha(\emptyset))$ and
$f^\lambda(\emptyset) = \bigcup_{\beta < \lambda} f^\beta(\emptyset)$ for every limit ordinal
$\lambda$; and $f^0(S) = S$, $f^{\alpha+1}(S) = f(f^\alpha(S))$ and
$f^\lambda(S) = \bigcap_{\beta < \lambda} f^\beta(S)$ for every limit ordinal $\lambda$. Let
$\kappa$ be the least cardinal greater than the cardinality $|S|$ of `S`. Then the least fixed
point and the greatest fixed point of `f`, in the complete lattice of sets of members of `S`
ordered by inclusion, are

$$\operatorname{lfp} f = \bigcup_{\alpha < \kappa} f^\alpha(\emptyset), \qquad
\operatorname{gfp} f = \bigcap_{\alpha < \kappa} f^\alpha(S),$$

where $\alpha$ ranges over the ordinals less than $\kappa$.

Source: [J. Bradfield and C. Stirling, *Modal mu-calculi* (§3.2, pp. 6–7 of the authors' preprint
of 15 November 2005) (not read; unverified)][bradfield2005modalmucalculi]. -/
theorem lfp_eq_biUnion_and_gfp_eq_biInter (f : Set S →o Set S) (it jt : Ordinal.{u} → Set S)
    (hit0 : it 0 = ∅) (hitsucc : ∀ a, it (a + 1) = f (it a))
    (hitlim : ∀ a, IsSuccLimit a → it a = ⋃ b < a, it b)
    (hjt0 : jt 0 = Set.univ) (hjtsucc : ∀ a, jt (a + 1) = f (jt a))
    (hjtlim : ∀ a, IsSuccLimit a → jt a = ⋂ b < a, jt b) :
    f.lfp = ⋃ a < (succ #S).ord, it a ∧ f.gfp = ⋂ a < (succ #S).ord, jt a := by
  have hit := eq_lfpApprox_of_iterates f it hit0 hitsucc hitlim
  have hjt := eq_gfpApprox_of_iterates f jt hjt0 hjtsucc hjtlim
  constructor
  · apply le_antisymm
    · obtain ⟨a, ha, hfix⟩ := exists_lfpApprox_add_one_eq f
      rw [lfpApprox_add_one f bot_le] at hfix
      refine (f.lfp_le_fixed hfix).trans ?_
      rw [← hit a]
      exact Set.subset_iUnion₂ (s := fun b (_ : b < (succ #S).ord) => it b) a ha
    · refine Set.iUnion₂_subset fun a _ => ?_
      rw [hit a]
      exact lfpApprox_le_of_mem_fixedPoints f f.isFixedPt_lfp bot_le a
  · apply le_antisymm
    · refine Set.subset_iInter₂ fun a _ => ?_
      rw [hjt a]
      exact le_gfpApprox_of_mem_fixedPoints f f.isFixedPt_gfp le_top a
    · obtain ⟨a, ha, hfix⟩ := exists_gfpApprox_add_one_eq f
      rw [gfpApprox_add_one f le_top] at hfix
      refine (Set.iInter₂_subset (s := fun b (_ : b < (succ #S).ord) => jt b) a ha).trans ?_
      rw [hjt a]
      exact f.le_gfp hfix.ge

end OrderHom
