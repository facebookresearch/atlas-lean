/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Data.ZMod.Basic
import MathlibExt.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.OrderOfElement

/-!
# Hom into integral singular chains

Putting the coefficient group in the source of Hom produces a chain complex, not the ordinary
Hom cochain complex. The integer, finite cyclic, and rational sources have very different
behavior. A map into an integral chain group is determined by its integer-valued simplex
coordinates, even when there are infinitely many singular simplices.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.1,
  Exercise 4, p. 205. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex
open scoped Simplicial

universe u

namespace AlgebraicTopology

/-- **Hom from a fixed group into singular chains.** For an abelian group $G$ and a topological
space $X$, form the chain complex with degree-$n$ group $\operatorname{Hom}(G,C_n(X;\mathbb Z))$
and boundary $a\mapsto\partial\circ a$. A continuous map acts covariantly by postcomposition
with its map on integral singular chains.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, Exercise 4, p. 205, for the chain complex. -/
@[expose] def homIntoSingularChains (G : AddCommGrpCat.{u}) :
    TopCat.{u} ⥤ ChainComplex AddCommGrpCat.{u} ℕ :=
  singularIntegralChainFunctor ⋙ (preadditiveCoyoneda.obj (op G)).mapHomologicalComplex (.down ℕ)

/-- **The integer source recovers integral singular chains.** For every topological space $X$,
evaluation at $1$ identifies the chain complex $\operatorname{Hom}(\mathbb Z,C_*(X;\mathbb Z))$
with $C_*(X;\mathbb Z)$, naturally in $X$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, Exercise 4, p. 205, which asks for the homology. The chain-level natural
isomorphism is the comparison used here. -/
def homIntoSingularChainsIntIso :
    homIntoSingularChains singularIntegralCoefficients.{u} ≅ singularIntegralChainFunctor.{u} :=
  Functor.isoWhiskerLeft _ (NatIso.mapHomologicalComplex AddCommGrpCat.preadditiveCoyonedaObjIsoId
    (.down ℕ) ≪≫ Functor.mapHomologicalComplexIdIso _ _) ≪≫ Functor.rightUnitor _

@[simp]
theorem homIntoSingularChainsIntIso_apply (X : TopCat.{u}) (n : ℕ)
    (a : singularIntegralCoefficients.{u} ⟶ (singularIntegralChainFunctor.obj X).X n) :
    (homIntoSingularChainsIntIso.hom.app X).f n a = a (ULift.up (1 : ℤ)) := by
  rfl

private def simplexCoordinates (X : TopCat.{u}) (n : ℕ) :
    (singularIntegralChainFunctor.obj X).X n ≅
      AddCommGrpCat.of ((TopCat.toSSet.obj X) _⦋n⦌ →₀ ULift.{u} ℤ) := by
  let I := (TopCat.toSSet.obj X) _⦋n⦌
  let F := forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}
  let s := ModuleCat.finsuppCocone ℤ (ULift.{u} ℤ) I
  let hs := (Cofan.isColimitMapCoconeEquiv F (fun _ : I => ModuleCat.of ℤ (ULift.{u} ℤ)) s)
    (isColimitOfPreserves F (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{u} ℤ) I))
  exact ((TopCat.toSSet.obj X).isColimitChainComplexXCofan singularIntegralCoefficients n)
    |>.coconePointUniqueUpToIso hs

private theorem zeroTerm (G : AddCommGrpCat.{u}) (hG : ∀ a : G →+ ℤ, a = 0)
    (X : TopCat.{u}) (n : ℕ) : IsZero (((homIntoSingularChains G).obj X).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply AddCommGrpCat.ext
  intro f
  change (f : G ⟶ (singularIntegralChainFunctor.obj X).X n) = 0
  let e := simplexCoordinates X n
  apply (cancel_mono e.hom).mp
  refine Eq.trans ?_ (zero_comp : (0 : G ⟶ _) ≫ e.hom = 0).symm
  apply AddCommGrpCat.ext
  intro g
  apply Finsupp.ext
  intro i
  let χ := (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).toAddMonoidHom.comp
    ((Finsupp.applyAddHom i).comp (f ≫ e.hom).hom)
  exact ULift.ext (DFunLike.congr_fun (hG χ) g)

private def pointModel (G : AddCommGrpCat.{u}) :
    HomotopyEquiv ((homIntoSingularChains G).obj (TopCat.of PUnit.{u+1}))
      ((ChainComplex.single₀ AddCommGrpCat).obj (AddCommGrpCat.of (G →+ ℤ))) := by
  let X := TopCat.of PUnit.{u+1}
  let Z := singularIntegralCoefficients.{u}
  let F := preadditiveCoyoneda.obj (op G)
  let i := singularChainComplexFunctorIsoOfTotallyDisconnectedSpace AddCommGrpCat Z X
  let j := (ChainComplex.alternatingConst.mapIso (coproductUniqueIso (fun _ : PUnit.{u+1} => Z)))
  let e := (HomotopyEquiv.ofIso (i ≪≫ j)).trans (ChainComplex.alternatingConstHomotopyEquiv Z)
  let t : F.obj Z ≅ AddCommGrpCat.of (G →+ ℤ) :=
    (AddCommGrpCat.homAddEquiv.trans (AddEquiv.ulift.addMonoidHomCongrRight)).toAddCommGrpIso
  exact (F.mapHomotopyEquiv e).trans (HomotopyEquiv.ofIso
    ((singleMapHomologicalComplex F (.down ℕ) 0).app Z ≪≫ (ChainComplex.single₀ _).mapIso t))

/-- **Hom into the chains of a point detects integer-valued homomorphisms.** Let $G$ be an
abelian group. In degree zero the homology of $\operatorname{Hom}(G,C_*(*;\mathbb Z))$ for a
one-point space is isomorphic to $\operatorname{Hom}(G,\mathbb Z)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, Exercise 4, p. 205, for the construction. The formula at a point for
arbitrary $G$ is derived here. -/
def homIntoSingularChainsPointZeroIso (G : AddCommGrpCat.{u}) :
    ((homIntoSingularChains G).obj (TopCat.of PUnit.{u+1})).homology 0 ≅
      AddCommGrpCat.of (G →+ ℤ) :=
  (pointModel G).toHomologyIso 0 ≪≫ singleObjHomologySelfIso _ _ _

theorem isZero_homIntoSingularChainsPoint_succ (G : AddCommGrpCat.{u}) (n : ℕ) :
    IsZero (((homIntoSingularChains G).obj (TopCat.of PUnit.{u+1})).homology (n + 1)) :=
  (isZero_single_obj_homology (.down ℕ) 0 (AddCommGrpCat.of (G →+ ℤ)) (n + 1) (by omega)).of_iso
    ((pointModel G).toHomologyIso (n + 1))

/-- **Vanishing criterion for Hom into integral singular chains.** Let $G$ be an abelian
group. The homology of $\operatorname{Hom}(G,C_*(X;\mathbb Z))$ vanishes in every degree for
every topological space $X$ if and only if every homomorphism $G\to\mathbb Z$ is zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, Exercise 4, p. 205, for the integer, finite cyclic and rational sources.
The criterion for an arbitrary source group is derived here. -/
theorem homIntoSingularChains_vanish_iff (G : AddCommGrpCat.{u}) :
    (∀ (X : TopCat.{u}) (n : ℕ), IsZero (((homIntoSingularChains G).obj X).homology n)) ↔
      ∀ a : G →+ ℤ, a = 0 := by
  constructor
  · intro h a
    have hz := (h (TopCat.of PUnit.{u+1}) 0).of_iso (homIntoSingularChainsPointZeroIso G).symm
    exact ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) a
  · intro h X n
    exact (ExactAt.of_isZero (zeroTerm G h X n)).isZero_homology

private theorem torsion_characters (G : AddCommGrpCat.{u}) (h : ∀ x : G, IsOfFinAddOrder x)
    (a : G →+ ℤ) : a = 0 := by
  ext x
  obtain ⟨n, hn, hx⟩ := (h x).exists_nsmul_eq_zero
  have e : (n : ℤ) * a x = 0 := by simp only [← nsmul_eq_mul, ← map_nsmul, hx, map_zero]
  exact (mul_eq_zero.mp e).resolve_left (Int.natCast_ne_zero.mpr hn.ne')

private theorem divisible_characters (G : AddCommGrpCat.{u}) [IsDivisibleBy G ℤ]
    (a : G →+ ℤ) : a = 0 := by
  ext x
  let m := |a x| + 1
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨y, hy⟩ := IsDivisibleBy.exists_div x hm.ne'
  apply Int.eq_zero_of_abs_lt_dvd (m := m) _ (by dsimp [m]; omega)
  refine ⟨a y, ?_⟩
  calc
    a x = a (m • y) := congrArg a hy.symm
    _ = m • a y := a.map_zsmul m y
    _ = m * a y := by simp

/-- **Finite cyclic and rational sources give zero chains.** For every topological space $X$,
every $n\ge0$, and every $m>0$, both $\operatorname{Hom}(\mathbb Z/m,C_n(X;\mathbb Z))$ and
$\operatorname{Hom}(\mathbb Q,C_n(X;\mathbb Z))$ are zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, Exercise 4, p. 205, which asks for these homology groups. -/
theorem homIntoSingularChains_zmod_rat (X : TopCat.{u}) (n m : ℕ) [NeZero m] :
    IsZero (((homIntoSingularChains (AddCommGrpCat.of (ULift.{u} (ZMod m)))).obj X).X n) ∧
      IsZero (((homIntoSingularChains (AddCommGrpCat.of (ULift.{u} ℚ))).obj X).X n) :=
  ⟨zeroTerm _ (torsion_characters (AddCommGrpCat.of (ULift.{u} (ZMod m)))
      fun x => isOfFinAddOrder_of_finite (x : ULift.{u} (ZMod m))) X n,
    zeroTerm _ (divisible_characters (AddCommGrpCat.of (ULift.{u} ℚ))) X n⟩

/-- **Finite cyclic and rational sources give zero homology.** For every topological space $X$,
every $n\ge0$, and every $m>0$, the degree-$n$ homology of both chain complexes
$\operatorname{Hom}(\mathbb Z/m,C_*(X;\mathbb Z))$ and
$\operatorname{Hom}(\mathbb Q,C_*(X;\mathbb Z))$ is zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, Exercise 4, p. 205, which asks for these homology groups. -/
theorem isZero_homIntoSingularChains_zmod_rat_homology (X : TopCat.{u}) (n m : ℕ) [NeZero m] :
    IsZero (((homIntoSingularChains (AddCommGrpCat.of (ULift.{u} (ZMod m)))).obj X).homology n) ∧
      IsZero (((homIntoSingularChains (AddCommGrpCat.of (ULift.{u} ℚ))).obj X).homology n) :=
  ⟨(ExactAt.of_isZero (homIntoSingularChains_zmod_rat X n m).1).isZero_homology,
    (ExactAt.of_isZero (homIntoSingularChains_zmod_rat X n m).2).isZero_homology⟩

end AlgebraicTopology
