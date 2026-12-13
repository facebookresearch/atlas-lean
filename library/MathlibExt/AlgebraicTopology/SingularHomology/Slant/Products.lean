/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Slant.ProductChains
public import MathlibExt.Algebra.Homology.RightSlant.Readouts
import Mathlib.Tactic

/-!
# The two right-factor slant products on spaces
-/

@[expose] public noncomputable section
open CategoryTheory HomologicalComplex ChainComplex.RightSlant
open scoped TensorProduct MonoidalCategory
namespace AlgebraicTopology.SingularSlant
universe u
variable (R : Type u) [CommRing R] (X Y : TopCat.{u})

/-- **A homology class of a product slants by a cohomology class of its right factor.**
With coefficients in a commutative ring $R$, pair $H_{j+i}(X\times Y;R)$ with $H^j(Y;R)$ to
obtain $H_i(X;R)$. The Alexander–Whitney map sends a product chain to tensor chains before
contraction. The inputs are homology and cohomology classes, not chosen representatives.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 5, printed p. 280, with cellular formulas. The use of singular chains and the
Alexander–Whitney map gives a model for the operation on arbitrary spaces. -/
def homologySlant (j i : ℕ) :
    (chains R (TopCat.of (X × Y))).homology (j + i) ⊗ (cochains (chains R Y)).homology j ⟶
    (chains R X).homology i :=
  (β_ _ _).hom ≫ (𝟙 _ ⊗ₘ homologyMap (toTensor R X Y) (j + i)) ≫ homological _ _ j i

abbrev pullShuffle :=
  (linearHomCochainComplexFunctor R (ModuleCat R) (ModuleCat.of R R)).map (fromTensor R X Y).op

/-- **A cohomology class of a product slants by a homology class of its right factor.**
With coefficients in a commutative ring $R$, pair $H^{i+j}(X\times Y;R)$ with $H_j(Y;R)$ to
obtain $H^i(X;R)$. Pull a product cochain back along the shuffle map and evaluate on tensor
cells with a cycle from $Y$ in the second slot. Neither input requires a choice of section
of the cycles-to-homology map.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 5, printed p. 280, with cellular formulas. The shuffle map gives the
singular-chain version here. -/
@[no_expose] def cohomologySlant (i j : ℕ) :
    (cochains (chains R (TopCat.of (X × Y)))).homology (i + j) ⊗ (chains R Y).homology j ⟶
    (cochains (chains R X)).homology i :=
  (homologyMap (pullShuffle R X Y) (i + j) ⊗ₘ 𝟙 _) ≫ cohomological _ _ i j

lemma homologySlant_read (j i : ℕ) (z : (chains R (TopCat.of (X × Y))).cycles (j + i))
    (a : (cochains (chains R Y)).cycles j) :
    homologySlant R X Y j i (((chains R _).homologyπ (j + i) z) ⊗ₜ[R]
      ((cochains (chains R Y)).homologyπ j a)) = (chains R X).homologyπ i
      (cycleValue _ _ j i a (cyclesMap (toTensor R X Y) (j + i) z)) := by
  have e := ConcreteCategory.congr_hom (homologyπ_naturality (toTensor R X Y) (j + i)) z
  exact (congrArg (fun v => homological (chains R X) (chains R Y) j i
    (((cochains (chains R Y)).homologyπ j a) ⊗ₜ[R] v)) e).trans
    (homological_read (chains R X) (chains R Y) j i a _)

lemma cohomologySlant_read (i j : ℕ) (b : (cochains (chains R (TopCat.of (X × Y)))).cycles (i + j))
    (y : (chains R Y).cycles j) :
    cohomologySlant R X Y i j (((cochains (chains R _)).homologyπ (i + j) b) ⊗ₜ[R]
      ((chains R Y).homologyπ j y)) = (cochains (chains R X)).homologyπ i
      (cocycleSlice _ _ i j ((cyclesMap (pullShuffle R X Y) (i + j) b) ⊗ₜ[R] y)) := by
  have e := ConcreteCategory.congr_hom (homologyπ_naturality (pullShuffle R X Y) (i + j)) b
  exact (congrArg (fun v => cohomological (chains R X) (chains R Y) i j
    (v ⊗ₜ[R] ((chains R Y).homologyπ j y))) e).trans
    (cohomological_read (chains R X) (chains R Y) i j _ y)

/-- **A representative of cohomological slant evaluates on the shuffle chain.**
Let $b$ represent a cohomology class on $X\times Y$, and let $y$ represent a homology class on
$Y$. On a chain $x$ from $X$, the output representative evaluates to $b$ on the shuffle of
$x\otimes y$. Thus the cochain is evaluated on a chain in the product space, not on a tensor
silently regarded as a singular simplex.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 5, printed p. 280, for product cells. The singular representative is derived
here using the shuffle chain map. -/
lemma shuffle_read (i j : ℕ) (b : (cochains (chains R (TopCat.of (X × Y)))).cycles (i + j))
    (y : (chains R Y).cycles j) (x : (chains R X).X i) :
    ModuleCat.Hom.hom (A := (chains R X).X i) (B := ModuleCat.of R R) ((cochains _).iCycles i
      (cocycleSlice _ _ i j ((cyclesMap (pullShuffle R X Y) _ b) ⊗ₜ[R] y))) x =
    ModuleCat.Hom.hom (A := (chains R (TopCat.of (X × Y))).X (i + j)) (B := ModuleCat.of R R)
      ((cochains _).iCycles _ b) ((fromTensor R X Y).f _
        (cell _ _ i j _ rfl x ((chains R Y).iCycles j y))) := by
  apply (cocycle_on_cell (chains R X) (chains R Y) i j _ y x).trans
  have eq := ConcreteCategory.congr_hom (cyclesMap_i (pullShuffle R X Y) (i + j)) b
  let T := HomologicalComplex.tensorObj (chains R X) (chains R Y)
  exact congrArg (fun a : (cochains T).X (i + j)
    => ModuleCat.Hom.hom (A := _) (B := ModuleCat.of R R) a
      (cell (chains R X) (chains R Y) i j _ rfl x ((chains R Y).iCycles j y))) eq

end AlgebraicTopology.SingularSlant
