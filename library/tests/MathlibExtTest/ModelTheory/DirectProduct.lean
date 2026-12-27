/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.DirectProduct
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for direct products of algebras

Compile-time checks for `FirstOrder.Language.DirectProduct` on a type with one binary operation
symbol: in the direct product of two copies of $(\mathbb{N}, +)$ indexed by `Bool`, the operation
is addition in each coordinate; the product is again an algebra of that type; and the product of
the empty family has exactly one element and is also an algebra of that type.
-/

namespace MathlibExtTest.ModelTheory.DirectProduct

open FirstOrder FirstOrder.Language

-- The function symbols of a type with one binary operation symbol.
private inductive MagmaFunc : ℕ → Type
  | mul : MagmaFunc 2

-- The finite type with one binary operation symbol and no relation symbols.
private abbrev magmaLang : Language := ⟨MagmaFunc, fun _ => Empty⟩

-- The natural numbers under addition, as an algebra of that type.
private instance : magmaLang.Structure ℕ where
  funMap
    | .mul, x => x 0 + x 1
  RelMap r _ := (r : Empty).elim

private theorem isAlgebraic : magmaLang.IsAlgebraic := fun _ => inferInstanceAs (IsEmpty Empty)

private theorem finite_functions : Finite (Σ n, magmaLang.Functions n) :=
  Finite.of_surjective (fun _ : Unit => (⟨2, .mul⟩ : Σ n, MagmaFunc n)) <| by
    rintro ⟨n, f⟩
    cases f
    exact ⟨(), rfl⟩

private instance : IsFiniteTypeAlgebra magmaLang ℕ where
  isAlgebraic := isAlgebraic
  finite_functions := finite_functions
  nonempty := inferInstance

-- In the product of two copies of `(ℕ, +)`, the operation adds coordinatewise.
example (x y : DirectProduct fun _ : Bool => ℕ) (b : Bool) :
    ((Structure.funMap (L := magmaLang) MagmaFunc.mul ![x, y] :
        DirectProduct fun _ : Bool => ℕ) : Bool → ℕ) b =
      (x : Bool → ℕ) b + (y : Bool → ℕ) b := by
  exact DirectProduct.funMap_apply (L := magmaLang) MagmaFunc.mul ![x, y] b

-- Concretely, `(1, 2) + (10, 20) = (11, 22)`, read off at both coordinates.
example :
    ((Structure.funMap (L := magmaLang) MagmaFunc.mul
        ![(fun b => if b then 1 else 2 : Bool → ℕ), (fun b => if b then 10 else 20 : Bool → ℕ)] :
        DirectProduct fun _ : Bool => ℕ) : Bool → ℕ) = fun b => if b then 11 else 22 := by
  funext b
  cases b <;> rfl

-- The product of algebras of this type is again an algebra of this type.
example : IsFiniteTypeAlgebra magmaLang (DirectProduct fun _ : Bool => ℕ) := inferInstance

-- The product of the empty family has exactly one element, the empty function.
example (a b : DirectProduct fun _ : Empty => ℕ) : a = b := Subsingleton.elim a b

-- It is an algebra of this type as well; the type supplies the hypotheses on the language.
example : IsFiniteTypeAlgebra magmaLang (DirectProduct fun _ : Empty => ℕ) :=
  DirectProduct.isFiniteTypeAlgebra _ isAlgebraic finite_functions

end MathlibExtTest.ModelTheory.DirectProduct
