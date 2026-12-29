/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModelContracts
import MathlibExt.CategoryTheory.DGPathFactorization

/-!
# A span of surjections for a DG quasi-equivalence

For a DG functor `F`, the middle category has objects `(x, y, u)` with `u : F x ⟶ y`
invertible in degree-zero cohomology. Its Hom complexes record both components of a
square together with a homotopy witnessing commutativity.
-/

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGFibrations
open MathlibExt.CategoryTheory.DGModelContracts

namespace MathlibExt.CategoryTheory.DGQuasiEquivalenceSpan

universe u v w

variable {k : Type u} [CommRing k] {C : Type v} {D : Type w} [DGCategory k C] [DGCategory k D]

/-- A DG quasi-equivalence factors as a section followed by a projection. Both projections
are quasi-fully faithful and surjective on objects and in every degree on Hom complexes. -/
public theorem exists_span (F : EnrichedFunctor (Cochains k) C D) (hF : F.IsQuasiEquivalence) :
    ∃ (E : Type (max v w u)) (_ : DGCategory k E) (p : EnrichedFunctor (Cochains k) E C)
      (q : EnrichedFunctor (Cochains k) E D) (s : EnrichedFunctor (Cochains k) C E),
      s.comp (Cochains k) p = EnrichedFunctor.id (Cochains k) C ∧ s.comp (Cochains k) q = F ∧
      p.IsQuasiFullyFaithful ∧ Function.Surjective p.obj ∧
      (∀ x y n, Function.Surjective ((p.map x y).f n)) ∧
      q.IsQuasiFullyFaithful ∧ Function.Surjective q.obj ∧
      (∀ x y n, Function.Surjective ((q.map x y).f n)) := by
  have hsnd : (MappingPath.snd F).IsQuasiEquivalence := by
    apply isQuasiEquivalence_of_comp_left (MappingPath.isQuasiEquivalence_incl F)
    rwa [MappingPath.incl_comp_snd]
  refine ⟨MappingPath F, inferInstance, MappingPath.fst F, MappingPath.snd F, MappingPath.incl F,
    MappingPath.incl_comp_fst F, MappingPath.incl_comp_snd F,
    (MappingPath.isQuasiEquivalence_fst F).isQuasiFullyFaithful,
    fun x => ⟨MappingPath.const F x, rfl⟩, ?_, hsnd.isQuasiFullyFaithful, ?_, ?_⟩
  · exact fun X Y n a => ⟨((a, 0, 0) : MappingPath.Hom X Y n), rfl⟩
  · intro y
    obtain ⟨x, ⟨e⟩⟩ := hF.essentiallySurjective y
    obtain ⟨u, hu, -⟩ := exists_isHomotopyEquiv e
    exact ⟨⟨x, y, u, hu⟩, rfl⟩
  · exact fun X Y n b => ⟨((0, b, 0) : MappingPath.Hom X Y n), rfl⟩

end MathlibExt.CategoryTheory.DGQuasiEquivalenceSpan
