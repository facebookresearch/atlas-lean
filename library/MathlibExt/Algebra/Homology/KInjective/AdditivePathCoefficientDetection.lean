/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.KInjective.AdditivePathCoefficientTransport

/-!
# Detection by the original contractible-path projection

The original path projection is an epimorphism. Its actual coefficient square therefore
separates coefficient components and gives a necessary epimorphism condition for a
transported coefficient map. All complexes may be unbounded.

No injectivity, K-injectivity, exact products, or replacement-existence hypothesis is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  [HasBinaryBiproducts C]

/-- For a preadditive category `C` with binary biproducts, let `J` be any integer-indexed
cochain complex, `P(J)` its constructed contractible path, and `p_J : P(J) ⟶ J` its
original signed projection. For every integer `q`, the actual component is epi:
\(p_J^q : P(J)^q \twoheadrightarrow J^q\). This follows from the constructed split
augmentation with zero off-diagonal map, and requires no bound on `J`.

Source: derived here from `injectiveModelFibration_degreewise_epi`. -/
theorem injectiveModelPathProjection_component_epi (J : CochainComplex C ℤ) (q : ℤ) :
    Epi ((injectiveModelPathProjection J).f q) := by
  let ρ := injectiveModelPathProjection J
  let f₀ := injectiveModelFibration (0 : J ⟶ J)
  have h₀ : f₀ = (biprod.snd : J ⊞ injectiveModelPath J ⟶ injectiveModelPath J) ≫ ρ := by
    dsimp only [f₀, ρ]
    apply biprod.hom_ext' <;> simp [injectiveModelFibration]
  have hq : f₀.f q =
      (biprod.snd : J ⊞ injectiveModelPath J ⟶ injectiveModelPath J).f q ≫ ρ.f q :=
    congrArg (fun f : J ⊞ injectiveModelPath J ⟶ J => f.f q) h₀
  letI : Epi (f₀.f q) := injectiveModelFibration_degreewise_epi (0 : J ⟶ J) q
  constructor
  intro Z a b hab
  apply (cancel_epi (f₀.f q)).1
  calc
    f₀.f q ≫ a =
        ((biprod.snd : J ⊞ injectiveModelPath J ⟶ injectiveModelPath J).f q ≫ ρ.f q) ≫ a :=
      congrArg (fun t => t ≫ a) hq
    _ = (biprod.snd : J ⊞ injectiveModelPath J ⟶ injectiveModelPath J).f q ≫ (ρ.f q ≫ a) :=
      Category.assoc _ _ _
    _ = (biprod.snd : J ⊞ injectiveModelPath J ⟶ injectiveModelPath J).f q ≫ (ρ.f q ≫ b) :=
      congrArg (fun t =>
        (biprod.snd : J ⊞ injectiveModelPath J ⟶ injectiveModelPath J).f q ≫ t) hab
    _ = ((biprod.snd : J ⊞ injectiveModelPath J ⟶ injectiveModelPath J).f q ≫ ρ.f q) ≫ b :=
      (Category.assoc _ _ _).symm
    _ = f₀.f q ≫ b := (congrArg (fun t => t ≫ b) hq).symm

/-- In a preadditive category `C` with binary biproducts, for every cochain complex
`J : CochainComplex C ℤ`, the actual original path projection is an epimorphism of
cochain complexes: \(p_J : P(J) \twoheadrightarrow J\). This is a cancellation statement
for arbitrary cochain maps out of `J`; no cochain-map section is asserted.

Source: derived here from the component epimorphisms. -/
theorem injectiveModelPathProjection_epi (J : CochainComplex C ℤ) :
    Epi (injectiveModelPathProjection J) := by
  constructor
  intro Z a b hab
  ext q
  letI : Epi ((injectiveModelPathProjection J).f q) :=
    injectiveModelPathProjection_component_epi J q
  apply (cancel_epi ((injectiveModelPathProjection J).f q)).1
  exact congrArg (fun f : injectiveModelPath J ⟶ Z => f.f q) hab

end CochainComplex

namespace CategoryTheory.Functor

open CochainComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]

/-- Let `C,D` be independently universe-indexed preadditive categories with binary
biproducts, `F,F' : C ⥤ D` additive, and `H_F,H_F'` their actual functors on cochain
complexes. For coefficient natural transformations `θ,ψ : H_F ⟶ H_F'` and an arbitrary
complex `J`, write `M_θ,M_ψ : P(H_F(J)) ⟶ P(H_F'(J))` for the constructed transports.
Equality of these actual maps forces equality of the coefficient components:
\(M_\theta=M_\psi \Longrightarrow \theta_J=\psi_J : H_F(J)\to H_{F'}(J)\).
The proof cancels the original epimorphic projection in the two coefficient squares.

Source: derived here from `additivePathCoefficientMap_projection`. -/
theorem additivePathCoefficientMap_app_eq_of_eq
    (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (θ ψ : F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ))
    (J : CochainComplex C ℤ)
    (h : additivePathCoefficientMap F F' θ J = additivePathCoefficientMap F F' ψ J) :
    θ.app J = ψ.app J := by
  let ρ := injectiveModelPathProjection ((F.mapHomologicalComplex (.up ℤ)).obj J)
  let ρ' := injectiveModelPathProjection ((F'.mapHomologicalComplex (.up ℤ)).obj J)
  letI : Epi ρ := injectiveModelPathProjection_epi _
  apply (cancel_epi ρ).1
  calc
    ρ ≫ θ.app J = additivePathCoefficientMap F F' θ J ≫ ρ' :=
      (additivePathCoefficientMap_projection F F' θ J).symm
    _ = additivePathCoefficientMap F F' ψ J ≫ ρ' := congrArg (fun t => t ≫ ρ') h
    _ = ρ ≫ ψ.app J := additivePathCoefficientMap_projection F F' ψ J

/-- Let `C,D` be independently universe-indexed preadditive categories with binary
biproducts, `F,F' : C ⥤ D` additive, `H_F,H_F'` their actual cochain functors, and
`θ : H_F ⟶ H_F'`. For any complex `J`, if the constructed map
`M_θ : P(H_F(J)) ⟶ P(H_F'(J))` is epi, then the original coefficient component is epi:
\(M_\theta\text{ epi} \Longrightarrow \theta_J:H_F(J)\twoheadrightarrow H_{F'}(J)\).
This is a necessary condition obtained from the actual projection square.

Source: derived here from the original path projections and coefficient naturality. -/
theorem additivePathCoefficientMap_epi_app_of_epi
    (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ))
    (J : CochainComplex C ℤ) (h : Epi (additivePathCoefficientMap F F' θ J)) :
    Epi (θ.app J) := by
  let M := additivePathCoefficientMap F F' θ J
  let ρ := injectiveModelPathProjection ((F.mapHomologicalComplex (.up ℤ)).obj J)
  let ρ' := injectiveModelPathProjection ((F'.mapHomologicalComplex (.up ℤ)).obj J)
  letI : Epi M := h
  letI : Epi ρ' := injectiveModelPathProjection_epi _
  constructor
  intro Z a b hab
  have hpost : M ≫ (ρ' ≫ a) = M ≫ (ρ' ≫ b) := by
    calc
      M ≫ (ρ' ≫ a) = (M ≫ ρ') ≫ a := (Category.assoc _ _ _).symm
      _ = (ρ ≫ θ.app J) ≫ a :=
        congrArg (fun t => t ≫ a) (additivePathCoefficientMap_projection F F' θ J)
      _ = ρ ≫ (θ.app J ≫ a) := Category.assoc _ _ _
      _ = ρ ≫ (θ.app J ≫ b) := congrArg (fun t => ρ ≫ t) hab
      _ = (ρ ≫ θ.app J) ≫ b := (Category.assoc _ _ _).symm
      _ = (M ≫ ρ') ≫ b :=
        (congrArg (fun t => t ≫ b) (additivePathCoefficientMap_projection F F' θ J)).symm
      _ = M ≫ (ρ' ≫ b) := Category.assoc _ _ _
  exact (cancel_epi ρ').1 ((cancel_epi M).1 hpost)

end CategoryTheory.Functor
