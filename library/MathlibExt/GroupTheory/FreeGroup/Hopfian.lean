/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Reduce
import MathlibExt.GroupTheory.FreeGroup.ResiduallyFinite
import MathlibExt.GroupTheory.ResiduallyFinite.Hopfian

/-!
# Finitely generated free groups are Hopfian

A finitely generated free group is Hopfian: every surjective endomorphism is injective and is the
underlying homomorphism of an automorphism. Finite generation is needed: on a free basis
$a_0, a_1, a_2, \ldots$ indexed by the natural numbers, sending $a_0$ to $1$ and each $a_{i+1}$ to
$a_i$ defines a surjective endomorphism that is not injective
(`IsFreeGroup.injective_of_surjective_of_fg_and_shift_not_injective`).

## Implementation notes

* The first part is a corollary of Mal'cev's theorem,
  `MonoidHom.injective_of_surjective_of_fg_of_residuallyFinite`, applied to the free group on the
  generators of the free group, which is residually finite by `FreeGroup.instResiduallyFinite`.
* The first part applies to a free group on a finite basis, which is finitely generated.

## References

* G. D. Torres, *Combinatorial Group Theory*, lecture notes, Spring 2021,
  https://web.ma.utexas.edu/users/gdavtor/notes/comb_group_theory.pdf: Section 2.2 (p. 6),
  Theorem 2.13 (p. 7), Definition 2.29 and Theorem 2.30 (p. 10), Corollary 2.31 (p. 11).
-/

@[expose] public section

universe u

namespace IsFreeGroup

open Function

/-- **Finitely generated free groups are Hopfian.**

1. Let $F$ be a free group that is finitely generated, for instance a free group on a finite
   basis. Then every surjective endomorphism $f : F \to F$ is injective and is the underlying
   homomorphism of a group automorphism of $F$.
2. Finite generation is needed. Let $F$ be a group with a free basis $a_0, a_1, a_2, \ldots$
   indexed by the natural numbers. There is an endomorphism $\varphi$ of $F$ with
   $\varphi(a_0) = 1$ and $\varphi(a_{i+1}) = a_i$ for every $i$, and every such endomorphism is
   surjective and not injective.

Source: part 1 is Corollary 2.31 of G. D. Torres, "Combinatorial Group Theory", lecture notes,
Spring 2021, p. 11, https://web.ma.utexas.edu/users/gdavtor/notes/comb_group_theory.pdf, which is
stated there for the free group of rank $n$, a group being Hopfian when every surjective
homomorphism from it to itself is an isomorphism (Definition 2.29, p. 10). The notes observe that
a free group is finitely generated exactly when its rank is finite (p. 6), and derive the
corollary from Mal'cev's theorem that finitely generated residually finite groups are Hopfian
(Theorem 2.30, p. 10) and the residual finiteness of free groups (Theorem 2.13, p. 7). Part 2 is
derived here. -/
theorem injective_of_surjective_of_fg_and_shift_not_injective :
    (∀ (F : Type u) [Group F] [IsFreeGroup F] [Group.FG F] (f : F →* F), Surjective f →
        Injective f ∧ ∃ e : F ≃* F, e.toMonoidHom = f) ∧
      ∀ (F : Type u) [Group F] (a : FreeGroupBasis ℕ F),
        (∃ φ : F →* F, φ (a 0) = 1 ∧ ∀ i, φ (a (i + 1)) = a i) ∧
          ∀ φ : F →* F, φ (a 0) = 1 → (∀ i, φ (a (i + 1)) = a i) →
            Surjective φ ∧ ¬ Injective φ := by
  constructor
  · intro F _ _ _ f hf
    -- Conjugate `f` to an endomorphism of the free group on the generators of `F`.
    let e := toFreeGroup F
    have : Group.FG (FreeGroup (Generators F)) :=
      Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
    let g : FreeGroup (Generators F) →* FreeGroup (Generators F) :=
      e.toMonoidHom.comp (f.comp e.symm.toMonoidHom)
    have hg : Surjective g := e.surjective.comp (hf.comp e.symm.surjective)
    have hginj := MonoidHom.injective_of_surjective_of_fg_of_residuallyFinite g hg
    have hinj : Injective f := by
      intro x y hxy
      have h : g (e x) = g (e y) := by simp [g, hxy]
      exact e.injective (hginj h)
    exact ⟨hinj, MulEquiv.ofBijective f ⟨hinj, hf⟩, by ext; rfl⟩
  · intro F _ a
    -- The basis generates `F`.
    have hcl : Subgroup.closure (Set.range a) = ⊤ := by
      have h1 : Subgroup.map a.repr.symm.toMonoidHom (Subgroup.closure (Set.range FreeGroup.of)) =
          Subgroup.closure (Set.range a) := by
        rw [MonoidHom.map_closure, ← Set.range_comp]
        rfl
      rw [← h1, FreeGroup.closure_range_of, Subgroup.map_top_of_surjective _ a.repr.symm.surjective]
    have ha0 : a 0 ≠ 1 := by
      intro h
      have h' := congrArg a.repr h
      rw [a.repr_apply_coe, map_one] at h'
      exact FreeGroup.of_ne_one 0 h'
    refine ⟨⟨a.lift fun i => if i = 0 then 1 else a (i - 1), ?_, fun i => ?_⟩, ?_⟩
    · simp
    · simp
    · intro φ h0 hsucc
      refine ⟨?_, fun hinj => ha0 (hinj (by rw [h0, map_one]))⟩
      rw [← MonoidHom.range_eq_top, eq_top_iff, ← hcl, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨a (i + 1), hsucc i⟩

end IsFreeGroup
