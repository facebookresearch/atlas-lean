/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Refinements

/-!
# Testing maps on pure local sections of iterated tensor products

For a scheme module presented by a sheafified presheaf with additive generators on every open,
its test sections detect equality of outgoing morphisms. Such presentations are preserved by
isomorphisms and by tensor products.
-/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons Scheme.Modules
open scoped TensorProduct
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies (localTensor)
universe u
namespace FractionDescent
noncomputable section
variable {X : Scheme.{u}}

/-- A presentation by a sheafified presheaf and additive generators of its sections. -/
structure Probes (M : X.Modules) where
  /-- Presenting presheaf of modules. -/
  raw : ModulePresheaves X
  /-- Its sheafification is the given sheaf. -/
  cover : (sheafifyModules X).obj raw ≅ M
  /-- Parameters for the local generators. -/
  args (U : X.Opens) : Type u
  /-- The presheaf section indexed by a parameter. -/
  sample {U : X.Opens} : args U → raw.obj (op U)
  /-- The indexed sections generate under addition. -/
  generate {U : X.Opens} (p : raw.obj (op U) → Prop)
    (base : ∀ a, p (sample a)) (zero : p 0) (add : ∀ a b, p a → p b → p (a + b)) : ∀ x, p x

namespace Probes
variable {A B C : X.Modules} {U : X.Opens}

/-- Send a local generator of the presentation into the presented sheaf. -/
def readout (e : Probes A) (x : e.args U) : Γ(A, U) :=
  e.cover.hom.app U (((moduleAdjunction X).unit.app e.raw).app' (op U) (e.sample x))

/-- Present a sheaf by its own underlying presheaf and all its sections. -/
def leaf (A : X.Modules) : Probes A where
  raw := A.val
  cover := SheafOfModules.sheafifyCounitIso X.sheaf.obj X.ringCatSheaf.property A
  args V := Γ(A, V)
  sample x := x
  generate _ h _ _ := h

/-- Reading a leaf generator returns the original section. -/
lemma leaf_readout (A : X.Modules) (x : Γ(A, U)) : (leaf A).readout x = x :=
  congrArg (fun g : A.val ⟶ A.val ↦ g.app' (op U) x) ((moduleAdjunction
    X).right_triangle_components A)

/-- Transport a generating presentation through an isomorphism of sheaves. -/
def post (e : Probes A) (i : A ≅ B) : Probes B where
  __ := e
  cover := e.cover ≪≫ i

/-- Transporting a probe applies the sheaf isomorphism to the readout. -/
lemma post_readout (e : Probes A) (i : A ≅ B) (x : e.args U) :
    (e.post i).readout x = i.hom.app U (e.readout x) := rfl

/-- Pure tensors of additive generating families generate the tensor product additively. -/
lemma genTensor {R : Type*} [CommRing R] {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] {I J : Type*} (s : I → A) (t : J → B)
    (ha : ∀ (p : A → Prop), (∀ i, p (s i)) → p 0 → (∀ x y, p x → p y → p (x + y)) → ∀ x, p x)
    (hb : ∀ (p : B → Prop), (∀ i, p (t i)) → p 0 → (∀ x y, p x → p y → p (x + y)) → ∀ x, p x)
    (p : A ⊗[R] B → Prop) (base : ∀ i j, p (s i ⊗ₜ t j)) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) : ∀ x, p x := by
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact add x y hx hy
  | tmul a b =>
    apply ha (fun a => p (a ⊗ₜ[R] b)) _ _ _ a
    · intro i
      apply hb (fun b => p (s i ⊗ₜ[R] b)) (base i) _ _ b
      · simpa using zero
      · intro x y hx hy; simpa only [TensorProduct.tmul_add] using add _ _ hx hy
    · simpa using zero
    · intro x y hx hy; simpa only [TensorProduct.add_tmul] using add _ _ hx hy

/-- Present the tensor by the pairwise pure tensors of the two sets of generators. -/
def pair (e : Probes A) (f : Probes B) : Probes (moduleTensor X A B) where
  raw := e.raw ⊗ f.raw
  cover := asIso (pairComparison X e.raw f.raw) ≪≫ NativeTensorComparisons.tensorIso e.cover f.cover
  args V := e.args V × f.args V
  sample {V} x := e.sample x.1 ⊗ₜ[Γ(X, V)] f.sample x.2
  generate {V} p h := genTensor (R := Γ(X, V)) e.sample f.sample e.generate f.generate p (fun i j
    ↦ h (i, j))

/-- Reading a pair of generators gives their pure tensor section. -/
lemma pair_readout (e : Probes A) (f : Probes B) (x : e.args U) (y : f.args U) :
    (e.pair f).readout (U := U) (x, y) = localTensor _ _ _ (e.readout x) (f.readout y) :=
  (congrArg ((tensorMap e.cover.hom f.cover.hom).app U) (pairComparison_apply_tmul X _ _ _ _
    _)).trans
    (tensorMap_elem _ _ _ _)

/-- Two morphisms agree if they agree on all the test sections of the presentation. -/
lemma detect (e : Probes A) {f g : A ⟶ B} (h : ∀ (V : X.Opens) (x : e.args V),
    f.app V (e.readout x) = g.app V (e.readout x)) : f = g := by
  apply (cancel_epi e.cover.hom).mp
  apply ((moduleAdjunction X).homEquiv _ _).injective
  apply PresheafOfModules.hom_ext
  rintro ⟨V⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  let k (a : A ⟶ B) := (((moduleAdjunction X).homEquiv e.raw B) (e.cover.hom ≫ a)).app' (op V)
  change ∀ s, k f s = k g s
  exact e.generate _ (h V) ((map_zero _).trans (map_zero _).symm) (fun a b ha hb ↦
    (map_add _ _ _).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ _ _).symm))

end Probes
end
end FractionDescent

end
