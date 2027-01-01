/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.RightSlant.Homological
public import MathlibExt.Algebra.Homology.RightSlant.Cohomological
import Mathlib.Tactic

/-!
# Readouts on product representatives
-/

public noncomputable section
open CategoryTheory HomologicalComplex
open scoped TensorProduct MonoidalCategory
namespace ChainComplex.RightSlant
universe u
variable {R : Type u} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ)

lemma contract_projection (i j : ℕ) (a : L.X j ⟶ ModuleCat.of R R) :
    contract K L i j _ rfl a = tensorComponentProjection K L i j ≫ (𝟙 _ ⊗ₘ a) ≫ (ρ_ _).hom := by
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := L) (F := MonoidalCategory.curriedTensor _)
    (c := .down ℕ); intro k l e
  change k + l = i + j at e
  by_cases hk : k = i
  · subst k; obtain rfl : l = j := Nat.add_left_cancel e
    rw [tensorComponentProjection_ι_assoc]
    exact ιTensorObj_comp_linearYonedaPairingDesc (ModuleCat R) _ _ _ _ _
  · rw [contract_other K L i j k l e hk a, ← Category.assoc,
      tensorComponentProjection_other K L i j k l e (Or.inl hk), Limits.zero_comp]

/-- **Slanting the class of a pure product cycle scales the left class.**
If a tensor cycle is represented by $x\otimes y$ with $x$ a degree-$i$ cycle, slanting
by the class of a degree-$j$ cocycle $a$ returns $a(y)[x]$. This is the unsigned readout
even when $i$ and $j$ are both odd. There is no assumption that all homology classes of the
tensor complex are sums of pure products.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 5, printed p. 280, for the cellular formula. This readout is its consequence on
classes with a pure representative. -/
lemma on_product_cycle (i j : ℕ) (a : (cochains L).cycles j) (x : K.cycles i) (y : L.X j)
    (z : (tensorObj K L).cycles (j + i)) (hz : (tensorObj K L).iCycles _ z =
      cell K L i j _ (Nat.add_comm ..) (K.iCycles i x) y) :
    homological K L j i (((cochains L).homologyπ j a) ⊗ₜ[R] ((tensorObj K L).homologyπ _ z)) =
      ModuleCat.Hom.hom (A := L.X j) (B := ModuleCat.of R R) ((cochains L).iCycles j a) y •
        K.homologyπ i x := by
  let f : L.X j ⟶ ModuleCat.of R R := (cochains L).iCycles j a
  have hc (n : ℕ) (e : i + j = n) : contract K L i j n e f (cell K L i j n e (K.iCycles i x) y) =
      f y • K.iCycles i x := by subst n; exact contract_cell ..
  have h : cycleValue K L j i a z = f y • x := by
    apply (ModuleCat.mono_iff_injective (K.iCycles i)).mp inferInstance
    rw [cycleValue_read, hz, map_smul]; exact hc _ _
  rw [homological_read, h, map_smul]

lemma cocycle_on_cell (i j : ℕ) (b : (cochains (tensorObj K L)).cycles (i + j)) (y : L.cycles j)
    (x : K.X i) :
    ModuleCat.Hom.hom (A := K.X i) (B := ModuleCat.of R R)
      ((cochains K).iCycles i (cocycleSlice K L i j (b ⊗ₜ[R] y))) x =
    ModuleCat.Hom.hom (A := (tensorObj K L).X (i + j)) (B := ModuleCat.of R R)
      ((cochains _).iCycles _ b) (cell K L i j _ rfl x (L.iCycles j y)) := by
  exact congrArg (fun f : K.X i ⟶ ModuleCat.of R R => f x) (cocycleSlice_read K L i j b y)

end ChainComplex.RightSlant
