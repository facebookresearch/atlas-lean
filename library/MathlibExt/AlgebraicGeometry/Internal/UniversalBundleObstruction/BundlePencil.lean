/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.BundleScalarMatrix

@[expose] public noncomputable section

/-!
# Matrix pencils of maps of bundles
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.LinearAlgebra
open MathlibExt.LinearAlgebra.CyclicShiftMatrix.Internal

universe u
variable {X Y : Scheme.{u}} {M N : X.Modules} {P Q : Y.Modules}

-- A pair of bundle maps and the three perturbation terms.
structure Five (M N : X.Modules) where
  -- First original map.
  fst : M ⟶ N
  -- Second original map.
  snd : M ⟶ N
  -- Shift term.
  shift : M ⟶ N
  -- Diagonal term.
  diag : M ⟶ N
  -- Mixed term.
  mixed : M ⟶ N

namespace Five

variable (F : Five M N) (n : ℕ)

-- The five maps pulled back along a base change.
def pull (g : Y ⟶ X) : Five ((Scheme.Modules.pullback g).obj M)
    ((Scheme.Modules.pullback g).obj N) :=
  ⟨(Scheme.Modules.pullback g).map F.fst, (Scheme.Modules.pullback g).map F.snd,
    (Scheme.Modules.pullback g).map F.shift, (Scheme.Modules.pullback g).map F.diag,
    (Scheme.Modules.pullback g).map F.mixed⟩

-- The constant entries of the pencil.
def original (i : Fin n) : Fin n ⊕ Fin n → (M ⟶ N)
  | .inl j => if i = j then F.fst else 0
  | .inr j => if i = j then F.snd else 0

-- The variation of a pencil at the given matrix parameters.
def variation (S D : Matrix (Fin n) (Fin n) Γ(X, ⊤)) (i : Fin n) :
    Fin n ⊕ Fin n → (M ⟶ N)
  | .inl j => weightedMap (S i j) F.shift
  | .inr j => weightedMap (D i j) F.diag + weightedMap ((S * D) i j) F.mixed

-- The entries with a common deformation parameter.
def entry (S D : Matrix (Fin n) (Fin n) Γ(X, ⊤)) (a : Γ(X, ⊤)) (i : Fin n) (j : Fin n ⊕ Fin n) :
    M ⟶ N := F.original n i j + weightedMap a (F.variation n S D i j)

-- Pencil morphism on the direct sums of bundles.
def pencil (ζ u z : Γ(X, ⊤)) : copies (Fin n ⊕ Fin n) M ⟶ copies (Fin n) N :=
  arrayMap (F.entry n (CyclicShiftMatrix.Internal.shift u) (twistDiag ζ z) (z ^ n - 1))

-- A square of five maps.
structure Square {X : Scheme.{u}} {M N P Q : X.Modules} (F : Five M N) (G : Five P Q)
    (e : M ⟶ P) (d : N ⟶ Q) : Prop where
  fst : F.fst ≫ d = e ≫ G.fst
  snd : F.snd ≫ d = e ≫ G.snd
  shift : F.shift ≫ d = e ≫ G.shift
  diag : F.diag ≫ d = e ≫ G.diag
  mixed : F.mixed ≫ d = e ≫ G.mixed

variable {F n}

-- Base change commutes with the matrix pencil.
theorem pull_pencil (g : Y ⟶ X) (G : Five P Q)
    (e : (Scheme.Modules.pullback g).obj M ≅ P) (d : (Scheme.Modules.pullback g).obj N ≅ Q)
    (h : Square (F.pull g) G e.hom d.hom) (n : ℕ) (ζ u z : Γ(X, ⊤)) :
    (Scheme.Modules.pullback g).map (F.pencil n ζ u z) ≫ (pullCopies g d (Fin n)).hom =
      (pullCopies g e (Fin n ⊕ Fin n)).hom ≫ G.pencil n (g.appTop ζ) (g.appTop u) (g.appTop z) := by
  let φ := g.appTop.hom
  have hS : ∀ i j : Fin n, g.appTop (CyclicShiftMatrix.Internal.shift u i j) =
      CyclicShiftMatrix.Internal.shift (g.appTop u) i j := fun i j ↦
    congrArg (fun A : Matrix (Fin n) (Fin n) Γ(Y, ⊤) ↦ A i j) (shift_map φ u)
  have hD : ∀ i j : Fin n, g.appTop (twistDiag ζ z i j) = twistDiag (g.appTop ζ) (g.appTop z) i j :=
    fun i j ↦ congrArg (fun A : Matrix (Fin n) (Fin n) Γ(Y, ⊤) ↦ A i j) (twistDiag_map φ ζ z)
  have hSD : ∀ i j : Fin n, g.appTop ((CyclicShiftMatrix.Internal.shift (n := n) u *
      twistDiag (n := n) ζ z) i j) = (CyclicShiftMatrix.Internal.shift (n := n) (g.appTop u) *
      twistDiag (n := n) (g.appTop ζ) (g.appTop z)) i j := by
    intro i j
    simp only [Matrix.mul_apply, map_sum, map_mul, hS, hD]
  have h₁ := h.fst
  have h₂ := h.snd
  have h₃ := h.shift
  have h₄ := h.diag
  have h₅ := h.mixed
  simp only [pull] at h₁ h₂ h₃ h₄ h₅
  apply pullCopies_arrayMap
  intro i j
  cases j <;> simp only [entry, original, variation, Functor.map_add, pullback_weightedMap,
    map_sub, map_pow, map_one, Preadditive.add_comp, Preadditive.comp_add, weightedMap_post,
    weightedMap_pre, hS, hD, hSD, h₃, h₄, h₅] <;> split <;>
    simp only [Functor.map_zero, zero_comp, comp_zero, h₁, h₂]

end Five

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
