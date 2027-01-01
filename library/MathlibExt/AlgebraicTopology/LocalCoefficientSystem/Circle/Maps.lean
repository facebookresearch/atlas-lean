/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.LocalCoefficientSystem.Circle.Groups
import Mathlib.Tactic

/-!
# The two cellular maps of a positive-degree cover
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CellularTopology.CircleMonodromy
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] (T : A ≃ₗ[ℤ] A) (U : B ≃ₗ[ℤ] B)
variable {c : ComplexShape ℕ} {i j : ℕ} (h : c.Rel i j) (ne : i ≠ j)
variable (u v : A →ₗ[ℤ] B) (w : ∀ x, stepMap U (u x) = v (stepMap T x))

def squareMap : model T h ⟶ model U h :=
  mkHomFromDouble h ne (ModuleCat.ofHom u ≫ (source U h).inv)
    (ModuleCat.ofHom v ≫ (target U h ne).inv) (by
      rw [double_d _ h ne]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
      change ModuleCat.ofHom u ≫ arrow U ≫ _ = arrow T ≫ ModuleCat.ofHom v ≫ _
      rw [← Category.assoc, ← Category.assoc]; congr 1
      apply ModuleCat.hom_ext; exact LinearMap.ext w) (fun s _ => by
      rw [double_d_eq_zero₀ _ h _ _ ne.symm, comp_zero])

lemma map_source (x : A) : (squareMap T U h ne u v w).f i ((source T h).inv x) =
    (source U h).inv (u x) := by
  unfold squareMap; rw [mkHomFromDouble_f₀]; change (source U h).inv
    (u ((source T h).hom ((source T h).inv x))) = _; rw [Iso.inv_hom_id_apply]

lemma map_target (x : A) : (squareMap T U h ne u v w).f j ((target T h ne).inv x) =
    (target U h ne).inv (v x) := by
  unfold squareMap; rw [mkHomFromDouble_f₁]; change (target U h ne).inv
    (v ((target T h ne).hom ((target T h ne).inv x))) = _; rw [Iso.inv_hom_id_apply]

abbrev restrictFixed : T.toLinearMap.fixedSubmodule →ₗ[ℤ] U.toLinearMap.fixedSubmodule :=
  (u.comp T.toLinearMap.fixedSubmodule.subtype).codRestrict _ fun x => (mem_fixed_iff U _).mpr
    ((w x.val).trans ((congrArg v ((mem_fixed_iff T _).mp x.property)).trans (map_zero _)))

lemma map_fixedClass (x : T.toLinearMap.fixedSubmodule) :
    homologyMap (squareMap T U h ne u v w) i (fixedClass T h ne x) =
      fixedClass U h ne (restrictFixed T U u v w x) := by
  apply homologyMap_moduleCatHomologyClass (c.next_eq' h) _ _ (squareMap T U h ne u v w) _ _
    (restrictFixed T U u v w) _ x
  intro z; exact map_source T U h ne u v w z.val

lemma map_fibreClass (x : A) : homologyMap (squareMap T U h ne u v w) j (fibreClass T h ne x) =
    fibreClass U h ne (v x) := by
  apply homologyMap_moduleCatHomologyClass rfl _ _ (squareMap T U h ne u v w) _ _ v _ x
  exact map_target T U h ne u v w

variable (d : ℕ)

-- A forward edge of the coarse line covers d consecutive edges; its vertex covers one vertex.
@[expose] def longEdge : model (T ^ d) h ⟶ model T h :=
  squareMap _ _ h ne (normMap T d) LinearMap.id (telescope' T d)

-- For the sum of the lifted vertices the transported coefficients are T ^ j a (0 ≤ j < d).
-- After contracting the tree of d-1 edges in the cover just one lifted edge crosses the cut.
@[expose] def sheets : model T h ⟶ model (T ^ d) h :=
  squareMap _ _ h ne LinearMap.id (normMap T d) fun x => (telescope T d x).symm

/-- **Finite circle covers act by the identity and the monodromy norm on marked classes.**
In the marked cellular model of a degree-$d$ circle cover, with upstairs transport $T^d$,
consider the chain map that is $N_d$ at the source of the differential and the identity at its
target, and the one that is the identity at the source and $N_d$ at the target. On classes the
first sends a fixed element $x$ to $N_d x$ and the class of $a$ to the class of $a$; the second
sends a fixed element to itself and the class of $a$ to the class of $N_d a$. In homology these
are the projection and the transfer; in cohomology, the transfer and the pullback.

Source: Derived here for the cellular model of the problem posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 1, printed p. 336, for the sign system. The finite-cover formulas are derived
here, with the sum-of-lifts convention of §3.G, printed p. 321. -/
lemma cover_classes (x : (T ^ d).toLinearMap.fixedSubmodule) (y : T.toLinearMap.fixedSubmodule)
    (a : A) :
    homologyMap (longEdge T h ne d) i (fixedClass _ h ne x) = fixedClass T h ne
      ⟨normMap T d x.val, (mem_fixed_iff T _).mpr
        ((telescope' T d x.val).trans ((mem_fixed_iff (T ^ d) _).mp x.property))⟩ ∧
    homologyMap (longEdge T h ne d) j (fibreClass _ h ne a) = fibreClass T h ne a ∧
    homologyMap (sheets T h ne d) i (fixedClass T h ne y) = fixedClass (T ^ d) h ne
      ⟨y.val, (mem_fixed_iff (T ^ d) _).mpr ((telescope T d y.val).symm.trans
        ((congrArg (normMap T d) ((mem_fixed_iff T _).mp y.property)).trans (map_zero _)))⟩ ∧
    homologyMap (sheets T h ne d) j (fibreClass T h ne a) =
      fibreClass (T ^ d) h ne (normMap T d a) :=
  ⟨map_fixedClass (T ^ d) T h ne _ _ _ x, map_fibreClass (T ^ d) T h ne _ _ _ a,
    map_fixedClass T (T ^ d) h ne _ _ _ y, map_fibreClass T (T ^ d) h ne _ _ _ a⟩

end CellularTopology.CircleMonodromy
