/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricPairingNaturality.Raw
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Identity and composition of raw Hochschild coefficient maps

Prove identity and composition for the lifted regular maps, the symmetric bar
maps and their raw Hochschild chain maps. The maps depend on the coefficient
and algebra maps and respect proof irrelevance of the compatibility witnesses.
-/

@[expose] public section
noncomputable section
open CategoryTheory Opposite
open scoped Simplicial TensorProduct MonoidalCategory
universe u v₁ v₂ v₃ z w₁ w₂ w₃

namespace ModuleCat.Algebra.Hochschild

section
variable {k : Type u} [CommRing k]
  {A : Type v₁} [Ring A] [Algebra k A]
  {B : Type v₂} [Ring B] [Algebra k B]
  {M N : Type (max u v₁ v₂ z)} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N]
  [Module A M]
  [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [Module B N]
  [Module Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N]
  [SMulCommClass k B N] [SMulCommClass k Bᵐᵒᵖ N]
  [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]

/-- Let k be commutative, A,B associative unital k-algebras, and M,N
compatible bimodules in the common carrier universe max{u,v_A,v_B,z}.
Let g : A → B be multiplicative and k-linear, and f : M → N k-linear
with f(am) = g(a)f(m) and f(ma) = f(m)g(a).
The coefficient-first Hochschild chain maps constructed from any two
witnesses of these same action equations are equal. -/
theorem map_witness_independent (g : A →ₙₐ[k] B) (f : M →ₗ[k] N)
    (hl hl' : ∀ a m, f (a • m) = g a • f m)
    (hr hr' : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m) :
    map.{u, v₁, v₂, max u v₁ v₂ z} g f hl hr =
      map.{u, v₁, v₂, max u v₁ v₂ z} g f hl' hr' := by
  cases Subsingleton.elim hl hl'
  cases Subsingleton.elim hr hr'
  rfl

end


namespace Symmetric

section Regular
variable {k : Type u} [CommRing k]
  {A : Type v₁} [Ring A] [Algebra k A]
  {B : Type v₂} [Ring B] [Algebra k B]
  {C : Type v₃} [Ring C] [Algebra k C]

/-- For a commutative ring k and an associative unital k-algebra A,
lifting the regular coefficient map of id_A gives the identity
k-linear map on ULift A at every chosen lift height. -/
theorem regularCoefficientMap_id :
    (regularCoefficientMap (NonUnitalAlgHom.id k A) :
      ULift.{w₁} A →ₗ[k] ULift.{w₁} A) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  apply ULift.ext
  rfl

/-- Let k be commutative, A,B,C associative unital k-algebras, and
g : A → B, h : B → C multiplicative k-linear maps. At arbitrary
independent coefficient lift heights, the lifted regular map of h
after that of g is the lifted map of h ∘ g. -/
theorem regularCoefficientMap_comp (g : A →ₙₐ[k] B) (h : B →ₙₐ[k] C) :
    (regularCoefficientMap h : ULift.{w₂} B →ₗ[k] ULift.{w₃} C).comp
        (regularCoefficientMap g : ULift.{w₁} A →ₗ[k] ULift.{w₂} B) =
      (regularCoefficientMap (h.comp g) : ULift.{w₁} A →ₗ[k] ULift.{w₃} C) := by
  apply LinearMap.ext
  intro a
  apply ULift.ext
  rfl

end Regular

section
variable {k : Type u} [CommRing k]
  {A : Type v₁} [CommRing A] [Algebra k A]
  {M : Type (max u v₁ z)} [AddCommGroup M]
  [Module k M]
  [Module A M]
  [IsScalarTower k A M]

attribute [local instance] opModule actionsComm kOpComm kOpTower
attribute [local instance] ModuleCat.Algebra.Hochschild.uliftSMulCommClass

/-- Let k be a commutative ring, A a commutative unital k-algebra,
and M an A-module whose action is compatible with its k-module
structure, regarded as a symmetric bimodule.
In every simplicial degree n, the coefficient bar component induced
by id_A and id_M is the identity of B_n(A,M), whose tensor coordinates
are M ⊗[k] A^{⊗n}. -/
theorem coefficientBarMapComponent_id (n : ℕ) :
    coefficientBarMapComponent.{u, v₁, v₁, max u v₁ z}
      (AlgHom.id k A) (LinearMap.id : M →ₗ[k] M) n =
        𝟙 ((coefficientBar k A M).obj (op ⦋n⦌)) := by
  have hi : linearMap (AlgHom.id k A).toNonUnitalAlgHom
      (LinearMap.id : M →ₗ[k] M) n = LinearMap.id := by
    change linearMap (NonUnitalAlgHom.id k A) (LinearMap.id : M →ₗ[k] M) n = _
    exact linearMap_id n
  change (coefficientBarObjIso k A M n).hom ≫
    ModuleCat.ofHom (linearMap (AlgHom.id k A).toNonUnitalAlgHom
      (LinearMap.id : M →ₗ[k] M) n) ≫ (coefficientBarObjIso k A M n).inv = _
  rw [hi]
  change (coefficientBarObjIso k A M n).hom ≫ 𝟙 _ ≫
    (coefficientBarObjIso k A M n).inv = _
  simp only [Category.id_comp, Iso.hom_inv_id]

/-- Let k be a commutative ring, A a commutative unital k-algebra,
and M an A-module whose action is compatible with its k-module
structure, regarded as a symmetric bimodule.
The simplicial coefficient bar map induced by id_A and id_M is
the identity morphism of B_•(A,M). -/
theorem coefficientBarMap_id :
    coefficientBarMap.{u, v₁, v₁, max u v₁ z}
      (AlgHom.id k A) (LinearMap.id : M →ₗ[k] M)
        (by intro a m; simp only [LinearMap.id_apply, AlgHom.id_apply]) =
        𝟙 (coefficientBar k A M) := by
  apply NatTrans.ext
  funext q
  obtain ⟨q⟩ := q
  cases q with
  | mk n =>
    simp only [coefficientBarMap, SimplicialObject.homOfComponents_app_mk]
    exact coefficientBarMapComponent_id n

/-- Let k be a commutative ring, A a commutative unital k-algebra,
and M an A-module whose action is compatible with its k-module
structure, regarded as a symmetric bimodule.
The Hochschild chain map induced by id_A and id_M is the identity
of C_*(A,M). Its degree-n tensor map is the identity on
M ⊗[k] A^{⊗n}. -/
theorem coefficientChainMap_id :
    coefficientChainMap.{u, v₁, v₁, max u v₁ z}
      (AlgHom.id k A) (LinearMap.id : M →ₗ[k] M)
        (by intro a m; simp only [LinearMap.id_apply, AlgHom.id_apply]) =
        𝟙 (chainComplex k A M) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact linearMap_id n

end

section
variable {k : Type u} [CommRing k]
  {A : Type v₁} [CommRing A] [Algebra k A]
  {B : Type v₂} [CommRing B] [Algebra k B]
  {M N : Type (max u v₁ v₂ z)} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N]
  [Module A M]
  [IsScalarTower k A M]
  [Module B N]
  [IsScalarTower k B N]

attribute [local instance] opModule actionsComm kOpComm kOpTower
attribute [local instance] ModuleCat.Algebra.Hochschild.uliftSMulCommClass

/-- Let k be a commutative ring, A,B commutative unital k-algebras,
and M,N compatible modules over A,B in a common carrier category.
Let g : A → B be a unital k-algebra homomorphism and f : M → N
k-linear with f(am) = g(a)f(m) for every a ∈ A and m ∈ M.
The two coefficient simplicial bar maps obtained from any two
witnesses of the same equation f(am) = g(a)f(m) are equal. -/
theorem coefficientBarMap_witness_independent (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf hg : ∀ a m, f (a • m) = g a • f m) :
    coefficientBarMap.{u, v₁, v₂, max u v₁ v₂ z} g f hf =
      coefficientBarMap.{u, v₁, v₂, max u v₁ v₂ z} g f hg := by
  cases Subsingleton.elim hf hg
  rfl

/-- Let k be a commutative ring, A,B commutative unital k-algebras,
and M,N compatible modules over A,B in a common carrier category.
Let g : A → B be a unital k-algebra homomorphism and f : M → N
k-linear with f(am) = g(a)f(m) for every a ∈ A and m ∈ M.
The two Hochschild chain maps obtained from any two witnesses of
the same coefficient-action equation are equal. -/
theorem coefficientChainMap_witness_independent (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf hg : ∀ a m, f (a • m) = g a • f m) :
    coefficientChainMap.{u, v₁, v₂, max u v₁ v₂ z} g f hf =
      coefficientChainMap.{u, v₁, v₂, max u v₁ v₂ z} g f hg := by
  cases Subsingleton.elim hf hg
  rfl

end

section
variable {k : Type u} [CommRing k]
  {A : Type v₁} [CommRing A] [Algebra k A]
  {B : Type v₂} [CommRing B] [Algebra k B]
  {C : Type v₃} [CommRing C] [Algebra k C]
  {M N P : Type (max u v₁ v₂ v₃ z)} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module k M] [Module k N] [Module k P]
  [Module A M]
  [IsScalarTower k A M]
  [Module B N]
  [IsScalarTower k B N]
  [Module C P]
  [IsScalarTower k C P]

attribute [local instance] opModule actionsComm kOpComm kOpTower
attribute [local instance] ModuleCat.Algebra.Hochschild.uliftSMulCommClass

/-- Let k be commutative, A,B,C commutative unital k-algebras, and M,N,P
compatible modules in the common carrier universe. For unital
k-algebra maps g : A → B, h : B → C and arbitrary k-linear maps
f : M → N, f′ : N → P, the degree-n tensor bar components satisfy
Φ_{h,f′,n} Φ_{g,f,n} = Φ_{h∘g,f′∘f,n}.
This component equality imposes no coefficient-action compatibility
condition on f or f′. -/
theorem coefficientBarMapComponent_comp (g : A →ₐ[k] B) (h : B →ₐ[k] C)
    (f : M →ₗ[k] N) (f' : N →ₗ[k] P) (n : ℕ) :
    coefficientBarMapComponent.{u, v₁, v₂, max u v₁ v₂ v₃ z} g f n ≫
      coefficientBarMapComponent.{u, v₂, v₃, max u v₁ v₂ v₃ z} h f' n =
    coefficientBarMapComponent.{u, v₁, v₃, max u v₁ v₂ v₃ z} (h.comp g) (f'.comp f) n := by
  apply (cancel_epi (coefficientBarObjIso k A M n).inv).1
  apply (cancel_mono (coefficientBarObjIso k C P n).hom).1
  simp only [coefficientBarMapComponent, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  apply ModuleCat.hom_ext
  exact linearMap_comp g.toNonUnitalAlgHom h.toNonUnitalAlgHom f f' n

/-- Let k be a commutative ring, A,B,C commutative unital k-algebras,
and M,N,P compatible modules over A,B,C in a common carrier category.
Let g : A → B and h : B → C be unital k-algebra maps, and let
f : M → N and f′ : N → P be k-linear with
f(am) = g(a)f(m) and f′(bn) = h(b)f′(n).
The simplicial coefficient bar maps compose as
B(h,f′) B(g,f) = B(h ∘ g, f′ ∘ f). The composite coefficient
compatibility is f′(f(am)) = h(g(a)) f′(f(m)). -/
theorem coefficientBarMap_comp (g : A →ₐ[k] B) (h : B →ₐ[k] C)
    (f : M →ₗ[k] N) (f' : N →ₗ[k] P)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (hf' : ∀ b n, f' (b • n) = h b • f' n) :
    coefficientBarMap.{u, v₁, v₂, max u v₁ v₂ v₃ z} g f hf ≫
      coefficientBarMap.{u, v₂, v₃, max u v₁ v₂ v₃ z} h f' hf' =
    coefficientBarMap.{u, v₁, v₃, max u v₁ v₂ v₃ z} (h.comp g) (f'.comp f)
      (fun a m => (congrArg f' (hf a m)).trans (hf' (g a) (f m))) := by
  apply NatTrans.ext
  funext q
  obtain ⟨q⟩ := q
  cases q with
  | mk n =>
    simp only [NatTrans.comp_app, coefficientBarMap,
      SimplicialObject.homOfComponents_app_mk]
    exact coefficientBarMapComponent_comp g h f f' n

/-- Let k be a commutative ring, A,B,C commutative unital k-algebras,
and M,N,P compatible modules over A,B,C in a common carrier category.
Let g : A → B and h : B → C be unital k-algebra maps, and let
f : M → N and f′ : N → P be k-linear with
f(am) = g(a)f(m) and f′(bn) = h(b)f′(n).
The coefficient Hochschild chain maps compose as
C(h,f′) C(g,f) = C(h ∘ g, f′ ∘ f), retaining the ordered
coefficient-first tensor formula in every degree. -/
theorem coefficientChainMap_comp (g : A →ₐ[k] B) (h : B →ₐ[k] C)
    (f : M →ₗ[k] N) (f' : N →ₗ[k] P)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (hf' : ∀ b n, f' (b • n) = h b • f' n) :
    coefficientChainMap.{u, v₁, v₂, max u v₁ v₂ v₃ z} g f hf ≫
      coefficientChainMap.{u, v₂, v₃, max u v₁ v₂ v₃ z} h f' hf' =
    coefficientChainMap.{u, v₁, v₃, max u v₁ v₂ v₃ z} (h.comp g) (f'.comp f)
      (fun a m => (congrArg f' (hf a m)).trans (hf' (g a) (f m))) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact linearMap_comp g.toNonUnitalAlgHom h.toNonUnitalAlgHom f f' n

end

end Symmetric
end ModuleCat.Algebra.Hochschild
