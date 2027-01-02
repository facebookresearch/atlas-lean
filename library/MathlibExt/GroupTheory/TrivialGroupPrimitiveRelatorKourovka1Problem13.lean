/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Replacing a relator of the trivial group by a primitive element (Kourovka Notebook Problem 1.13)

Kourovka Notebook, Archive of Solved Problems, Problem 1.13 (J. Stallings; M. D. Greendlinger): if a
finitely presented group is trivial, is it always possible to replace one of the defining words by a
primitive element without changing the group?
-/

module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.PresentedGroup
import MathlibExt.GroupTheory.PrimitiveReplacement.Alternating
import MathlibExt.GroupTheory.PrimitiveReplacement.Relators

@[expose] public section

namespace MathlibExt.GroupTheory.TrivialGroupPrimitiveRelatorKourovka1Problem13Wanted

/-!
Source: The Kourovka Notebook, 21st issue, Archive of Solved Problems, Problem 1.13.
UnsolvedMath record UM-00700011 (`KOU-1.13`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A finite presentation is `⟨x₁, …, xₙ | r₁, …, rₘ⟩` with relators `r : Fin m → FreeGroup (Fin n)`. A
primitive element of `Fₙ` is a member of some free basis. At least one generator is required: with
`n = 0` the empty presentation of the trivial group has no relator to replace and `F₀` has no
primitive element, so the claim would fail for a trivial reason. The counterexample below uses
three generators.
-/

/-- An element of the free group `F_n` is primitive if it belongs to some free basis of `F_n`. -/
def IsPrimitive {n : ℕ} (w : FreeGroup (Fin n)) : Prop :=
  ∃ (b : FreeGroupBasis (Fin n) (FreeGroup (Fin n))) (i : Fin n), b i = w

/-- The presentation `⟨x₁, …, xₙ | r₁, …, rₘ⟩` defines the trivial group. -/
def PresentsTrivialGroup {n m : ℕ} (r : Fin m → FreeGroup (Fin n)) : Prop :=
  Subsingleton (PresentedGroup (Set.range r))

/-- Kourovka 1.13 (J. Stallings): if a finite presentation `⟨x₁, …, xₙ | r₁, …, rₘ⟩` with `n ≥ 1`
defines the trivial group, then some defining relator `rᵢ` can be replaced by a primitive element of
the free group `F_n` so that the new presentation still defines the trivial group. -/
def trivialPresentationPrimitiveReplacement : Prop :=
  ∀ (n m : ℕ) (r : Fin m → FreeGroup (Fin n)), 1 ≤ n → PresentsTrivialGroup r →
    ∃ (i : Fin m) (w : FreeGroup (Fin n)), IsPrimitive w ∧
      PresentsTrivialGroup (Function.update r i w)

open Subgroup

-- Choose a basis containing the replacement word. Send that letter to 1 and the other
-- two to the given generators, regardless of which relator is being replaced.
private theorem exists_surjection_killing {S : Type*} [Group S] {a b : S}
    (hab : closure {a, b} = ⊤) {w : FreeGroup (Fin 3)} (hw : IsPrimitive w) :
    ∃ f : FreeGroup (Fin 3) →* S, Function.Surjective f ∧ f w = 1 := by
  obtain ⟨B, j, rfl⟩ := hw
  let v : Fin 3 → S := ![1, a, b] ∘ Equiv.swap j 0
  have hv : Function.Surjective (FreeGroup.lift v) := by
    rw [FreeGroup.lift_surjective_iff_closure_range_eq_top, show Set.range v = _ from
      (Equiv.swap j 0).surjective.range_comp ![1, a, b], eq_top_iff, ← hab]
    exact closure_mono (Set.pair_subset_iff.mpr ⟨⟨1, rfl⟩, ⟨2, rfl⟩⟩)
  refine ⟨(FreeGroup.lift v).comp B.repr.toMonoidHom, hv.comp B.repr.surjective, ?_⟩
  change FreeGroup.lift v (B.repr (B j)) = 1
  rw [B.repr_apply_coe, FreeGroup.lift_apply_of]
  simp [v]

/--
The Kourovka Archive records a negative answer to 1.13, citing Ivanov, who constructs a
balanced presentation of the trivial group in which no defining relator can be replaced by a free
generator (a member of a free basis, that is, a primitive element) with the altered presentation
still defining the trivial group; his abstract states that this solves the problems of Magnus and
Stallings (https://doi.org/10.1007/s00222-005-0497-1). The Baumslag-Myasnikov-Shpilrain list
(problem FP4) records the answer as yes for two generators and no for three (Ivanov). Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.13 (J. Stallings; M. D.
Greendlinger); resolution: S. V. Ivanov, On balanced presentations of the trivial group, Invent.
Math. 165 (2006), no. 3, 525-549, Kourovka Archive, Problem 1.13 (refutation); counterexample on
three generators, as recorded in the Baumslag-Myasnikov-Shpilrain open problems list, problem FP4,
https://shpilrain.ccny.cuny.edu/gworld/problems/probFP.html.
-/
public theorem trivialPresentationPrimitiveReplacement_refuted :
    ¬ trivialPresentationPrimitiveReplacement := by
  -- Use A₅, A₇ and A₉ for the three slots of a balanced presentation.
  let A (i : Fin 3) := ↥(alternatingGroup (Fin (2 * (i.val + 2) + 1)))
  have (i : Fin 3) : IsSimpleGroup (A i) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; omega)
  have hnc (i : Fin 3) : ¬ IsMulCommutative (A i) := by
    intro h
    have h' := alternatingGroup.isMulCommutative_iff_card_le_three.mp h
    rw [Nat.card_fin] at h'
    omega
  have hcard : Function.Injective fun i ↦ Nat.card (A i) := by
    intro i j h
    change Nat.card (A i) = Nat.card (A j) at h
    have h' := congrArg (2 * ·) h
    simp only [A, two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin] at h'
    have := (Nat.factorial_inj (by omega)).mp h'
    omega
  obtain ⟨r, hr, hkill⟩ := FreeGroup.exists_normalGenerators_for_simple_quotients A hnc hcard
  intro h
  have htriv : PresentsTrivialGroup r := QuotientGroup.subsingleton_iff.mpr hr
  obtain ⟨i, w, hw, hnew⟩ := h 3 3 r (by decide) htriv
  obtain ⟨a, b, hab⟩ : ∃ a b : A i, closure {a, b} = ⊤ :=
    alternatingGroup.exists_pair_generating_fin (by omega)
  obtain ⟨f, hf, hfw⟩ := exists_surjection_killing hab hw
  -- The new relators all lie in the kernel of a surjection onto a nontrivial group.
  have hle : normalClosure (Set.range (Function.update r i w)) ≤ f.ker := by
    apply normalClosure_le_normal
    refine Set.range_subset_iff.mpr fun k ↦ MonoidHom.mem_ker.mpr ?_
    by_cases hk : k = i
    · rw [hk, Function.update_self, hfw]
    · rw [Function.update_of_ne hk, hkill i f hf k hk]
  rw [QuotientGroup.subsingleton_iff.mp hnew] at hle
  have hproper : f.ker ≠ ⊤ := QuotientGroup.nontrivial_iff.mp
    (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv.nontrivial
  exact hproper (top_unique hle)

end MathlibExt.GroupTheory.TrivialGroupPrimitiveRelatorKourovka1Problem13Wanted
