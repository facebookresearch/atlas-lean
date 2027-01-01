/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Endotrivial.FixedBlocks
public import MathlibExt.GroupTheory.Endotrivial.ProjectiveTrace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Invariants

/-!
# The norm on endomorphisms of a permutation representation

For a finite group acting on a finite set, an invariant matrix supported on pairs
with trivial stabilizer gives an endomorphism in the image of the conjugation norm.
-/

@[expose] public section

namespace Endotrivial

variable {G X k : Type} [Group G] [MulAction G X] [Field k] [Fintype X]

private theorem translate_matrix (A : Matrix X X k) (g : G) (f : X → k) (i : X) :
    translate k G X k g (A.mulVecLin f) i =
      ∑ j, A (g⁻¹ • i) (g⁻¹ • j) * translate k G X k g f j :=
  (Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun j => A (g⁻¹ • i) j * f j)).symm

/-- An invariant matrix on a finite `G`-set over a field acts on functions
by a linear map commuting with every translate. The group can be infinite. -/
theorem Invariant.commutes {A : Matrix X X k} (h : Invariant G A) (g : G) (f : X → k) :
    A.mulVecLin (translate k G X k g f) = translate k G X k g (A.mulVecLin f) := by
  funext i
  rw [translate_matrix]
  simp only [h g⁻¹]
  rfl

/-- For a finite group acting on a finite set and an invariant matrix over a
field, if the matrix vanishes on pairs fixed by any common nonidentity element,
its linear map lies in the image of the norm for conjugation on endomorphisms
of the function space. -/
theorem Invariant.norm [Fintype G] {A : Matrix X X k} (h : Invariant G A)
    (hz : ∀ g : G, g ≠ 1 → ∀ i j : X, g • i = i → g • j = j → A i j = 0) :
    A.mulVecLin ∈ LinearMap.range ((translate k G X k).linHom (translate k G X k)).norm := by
  obtain ⟨b, hb⟩ := sum_translates (G := G) (fun z : X × X => A z.1 z.2)
    (fun g z => h g z.1 z.2) (fun z g hg e =>
      hz g hg _ _ (congrArg Prod.fst e) (congrArg Prod.snd e))
  let B := Matrix.of fun i j => b (i, j)
  refine ⟨B.mulVecLin, ?_⟩
  ext f i
  simp only [Representation.norm, LinearMap.sum_apply, Representation.linHom_apply,
    LinearMap.comp_apply, Finset.sum_apply, translate_matrix]
  simp only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [Finset.sum_comm]
  change _ = ∑ j, A i j * f j
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, ← Equiv.sum_comp (Equiv.inv G)]
  simp only [Equiv.inv_apply, inv_inv]
  exact congrArg (· * f j) (hb (i, j))

end Endotrivial
