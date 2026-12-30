/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import MathlibExt.RepresentationTheory.AdmissibleRepresentation.Exact

/-!
# Continuous admissible representations

The module topology on a finite-dimensional representation over a topological field makes
the action continuous exactly when all matrix coefficients are continuous. We use this criterion
to specify the continuous objects of `Rep` without choosing a topology on each carrier.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Representation

section Continuity

variable {F G V W : Type*} [Field F] [Group G] [TopologicalSpace G] [TopologicalSpace F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  {ρ : Representation F G V} {σ : Representation F G W}

/-- Every coefficient of the action, obtained by applying a linear functional to an orbit map,
is continuous from `G` to `F`. -/
def HasContinuousCoefficients (ρ : Representation F G V) : Prop :=
  ∀ (v : V) (l : Module.Dual F V), Continuous fun g => l (ρ g v)

namespace HasContinuousCoefficients

/-- For a finite-dimensional space with the module topology over a field with continuous ring
operations, continuity of the coefficients is equivalent to joint continuity of the action. -/
theorem iff_continuous [IsTopologicalRing F] [FiniteDimensional F V] [TopologicalSpace V]
    [IsModuleTopology F V] :
    ρ.HasContinuousCoefficients ↔ Continuous fun p : G × V => ρ p.1 p.2 := by
  constructor
  · intro h
    let b := Module.finBasis F V
    have := IsModuleTopology.toContinuousAdd F V
    have hc (v : V) : Continuous fun g => ρ g v := by
      have hs : Continuous fun g => ∑ i, b.coord i (ρ g v) • b i :=
        continuous_finsetSum _ fun i _ => (h v (b.coord i)).smul continuous_const
      exact hs.congr fun g => b.sum_repr (ρ g v)
    have hs : Continuous fun p : G × V => ∑ i, b.coord i p.2 • ρ p.1 (b i) :=
      continuous_finsetSum _ fun i _ =>
        ((IsModuleTopology.continuous_of_linearMap (b.coord i)).comp continuous_snd).smul
          ((hc (b i)).comp continuous_fst)
    refine hs.congr fun p => ?_
    conv => rhs; rw [← b.sum_repr p.2, map_sum]
    simp only [map_smul, Module.Basis.coord_apply]
  · intro h v l
    exact (IsModuleTopology.continuous_of_linearMap l).comp
      (h.comp (continuous_id.prodMk continuous_const))

/-- The restriction to any subrepresentation preserves continuity of coefficients. -/
theorem toRepresentation (hρ : ρ.HasContinuousCoefficients) (N : Subrepresentation ρ) :
    N.toRepresentation.HasContinuousCoefficients := by
  intro v l
  obtain ⟨l', rfl⟩ := LinearMap.exists_extend l
  exact hρ v l'

/-- The quotient by any subrepresentation preserves continuity of coefficients. -/
theorem quotient (hρ : ρ.HasContinuousCoefficients) (N : Subrepresentation ρ) :
    N.quotient.HasContinuousCoefficients := by
  intro v l
  obtain ⟨v, rfl⟩ := N.mkQ_surjective v
  exact hρ v (l.comp N.mkQ.toLinearMap)

/-- If addition in `F` is continuous, a binary direct sum of representations with continuous
coefficients has continuous coefficients. -/
theorem prod [ContinuousAdd F] (hρ : ρ.HasContinuousCoefficients)
    (hσ : σ.HasContinuousCoefficients) : (ρ.prod σ).HasContinuousCoefficients := by
  rintro ⟨v, w⟩ l
  have h := (hρ v (l.comp (LinearMap.inl F V W))).add (hσ w (l.comp (LinearMap.inr F V W)))
  refine h.congr fun g => ?_
  change l (ρ g v, 0) + l (0, σ g w) = l (ρ g v, σ g w)
  rw [← map_add]
  simp

/-- If addition and multiplication in `F` are continuous and the first factor is finite-dimensional,
the tensor product of representations with continuous coefficients has continuous coefficients. -/
theorem tprod [ContinuousAdd F] [ContinuousMul F] [FiniteDimensional F V]
    (hρ : ρ.HasContinuousCoefficients) (hσ : σ.HasContinuousCoefficients) :
    (ρ.tprod σ).HasContinuousCoefficients := by
  intro x l
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    let b := Module.finBasis F V
    have h : Continuous fun g => ∑ i, b.coord i (ρ g v) * l (b i ⊗ₜ[F] σ g w) :=
      continuous_finsetSum _ fun i _ =>
        (hρ v (b.coord i)).mul (hσ w (l.comp (TensorProduct.mk F V W (b i))))
    refine h.congr fun g => ?_
    rw [tprod_apply, TensorProduct.map_tmul]
    conv => rhs; rw [← b.sum_repr (ρ g v), TensorProduct.sum_tmul, map_sum]
    simp only [Module.Basis.coord_apply, ← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy

/-- If inversion in `G` is continuous, the dual of a finite-dimensional representation with
continuous coefficients has continuous coefficients. -/
theorem dual [ContinuousInv G] [FiniteDimensional F V] (hρ : ρ.HasContinuousCoefficients) :
    ρ.dual.HasContinuousCoefficients := by
  intro l L
  obtain ⟨v, rfl⟩ := (Module.evalEquiv F V).surjective L
  exact (hρ v l).comp continuous_inv

end HasContinuousCoefficients

end Continuity

universe u

/-- The object property defining the full subcategory of `Rep F G` of representations admissible
for `B` in dimension form with continuous matrix coefficients. Admissibility here includes finite
dimension and uses the invariants of the whole group.

Source: the dimension form of `Representation.IsAdmissible` for the whole group; for the regular
period-ring setting see Fontaine and Ouyang, *Theory of p-adic Galois Representations*, §3.1,
Theorem 3.14 (not read; unverified). The additional coefficient condition is imposed here. -/
def continuousAdmissible {F G B : Type*} [Field F] [Group G] [CommRing B] [Algebra F B]
    [TopologicalSpace G] [TopologicalSpace F] (act : G →* (B →ₐ[F] B)) :
    ObjectProperty (Rep.{u} F G) := fun X =>
  X.ρ.IsAdmissible act ⊤ ∧ X.ρ.HasContinuousCoefficients

end Representation
