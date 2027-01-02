/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import MathlibExt.GroupTheory.Freiheitssatz

/-!
# Free subgroups of countable rank

Let `t` and `y` be distinct elements of a free basis. By the splitting of the free group along `t`,
the conjugates of `y` by the powers of `t` form a free basis of the subgroup that they generate.
Selecting some of these conjugates gives free subgroups of every countable rank.
-/

/-- **A free group on at least two generators contains free subgroups of every countable rank.**
Let $F$ be a free group with a free basis of at least two elements, possibly infinite, and let $K$
be a finite or countably infinite set. Then some subgroup of $F$ has a free basis indexed by $K$. In
particular, $F$ contains free subgroups with arbitrarily large finite bases.

See also Clara Löh, Geometric Group Theory, lecture notes, Universität Regensburg, summer semester
2022 (version of July 29, 2022) (not read; unverified). This formalization makes no claim of
independence or priority. -/
public theorem FreeGroupBasis.exists_subgroup_basis_of_countable {ι F : Type*} [Group F]
    [Nontrivial ι] (b : FreeGroupBasis ι F) (κ : Type*) [Countable κ] :
    ∃ H : Subgroup F, Nonempty (FreeGroupBasis κ H) := by
  obtain ⟨t, y, hty⟩ := exists_pair_ne ι
  obtain ⟨σ, e, -⟩ := FreeGroup.magnusSplitting t
  obtain ⟨k, hk⟩ := exists_injective_nat κ
  let f : FreeGroup κ →* F := (b.repr.trans e).symm.toMonoidHom.comp
    (SemidirectProduct.inl.comp (FreeGroup.map fun i => (⟨y, hty.symm⟩, (k i : ℤ))))
  have hf : Function.Injective f := (b.repr.trans e).symm.injective.comp
    (SemidirectProduct.inl_injective.comp
      (FreeGroup.map_injective fun i j h => hk (by simpa using h)))
  exact ⟨f.range, ⟨.ofRepr (MonoidHom.ofInjective hf).symm⟩⟩
