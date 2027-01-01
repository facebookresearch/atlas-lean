/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.RightSlant.Contraction
public import MathlibExt.Algebra.Homology.TensorDifferentialDownNat
import Mathlib.Tactic

/-!
# Evaluating a cochain on a product cell
-/

@[expose] public noncomputable section
open CategoryTheory HomologicalComplex
open scoped TensorProduct MonoidalCategory
namespace ChainComplex.RightSlant
universe u
variable {R : Type u} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ)

abbrev cell (i j n : ℕ) (e : i + j = n) (x : K.X i) (y : L.X j) : (tensorObj K L).X n :=
  ιTensorObj K L i j n e (x ⊗ₜ[R] y)

lemma cell_d_zero_left (j n : ℕ) (h : 0 + j = n) (x : K.X 0) (y : L.X (j + 1)) :
    (tensorObj K L).d (n + 1) n (cell K L 0 (j + 1) (n + 1) (by omega) x y) =
      cell K L 0 j n h x (L.d (j + 1) j y) := by
  have e := ιTensorObj_comp_d_down_nat K L 0 (j + 1) n (by omega)
  simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Int.reduceNeg, pow_zero,
    Nat.add_one_sub_one, MonoidalCategory.id_tensorHom, one_smul, zero_add] at e
  exact ConcreteCategory.congr_hom e (x ⊗ₜ[R] y)

lemma cell_d_zero_right (i n : ℕ) (h : i + 0 = n) (x : K.X (i + 1)) (y : L.X 0) :
    (tensorObj K L).d (n + 1) n (cell K L (i + 1) 0 (n + 1) (by omega) x y) =
      cell K L i 0 n h (K.d (i + 1) i x) y := by
  have e := ιTensorObj_comp_d_down_nat K L (i + 1) 0 n (by omega)
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_one_sub_one,
    MonoidalCategory.tensorHom_id, add_zero] at e
  exact ConcreteCategory.congr_hom e (x ⊗ₜ[R] y)

lemma cell_d_both (i j n : ℕ) (h : i + j + 1 = n) (x : K.X (i + 1)) (y : L.X (j + 1)) :
    (tensorObj K L).d (n + 1) n (cell K L (i + 1) (j + 1) (n + 1) (by omega) x y) =
      cell K L i (j + 1) n (by omega) (K.d (i + 1) i x) y +
      (-1 : ℤ) ^ (i + 1) • cell K L (i + 1) j n (by omega) x (L.d (j + 1) j y) := by
  have e := ιTensorObj_comp_d_down_nat K L (i + 1) (j + 1) n (by omega)
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_one_sub_one,
    MonoidalCategory.tensorHom_id, Int.reduceNeg, MonoidalCategory.id_tensorHom] at e
  exact ConcreteCategory.congr_hom e (x ⊗ₜ[R] y)

lemma cell_d_cycle (i j n : ℕ) (h : i + j = n) (x : K.X (i + 1)) (y : L.cycles j) :
    (tensorObj K L).d (n + 1) n (cell K L (i + 1) j (n + 1) (by omega) x (L.iCycles j y)) =
      cell K L i j n h (K.d (i + 1) i x) (L.iCycles j y) := by
  cases j with
  | zero => exact cell_d_zero_right ..
  | succ k =>
    rw [cell_d_both K L i k n (by omega)]
    have e : L.d (k + 1) k (L.iCycles (k + 1) y) = 0 :=
        ConcreteCategory.congr_hom (L.iCycles_d ..) y
    simp only [e, cell, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]

/-- **Cohomological slant evaluates the product cochain with a fixed right input.**
For a cochain $b$ on $K\otimes L$ of degree $i+j$ and a chain $y\in L_j$, the resulting
cochain on $K_i$ sends $x$ to $b(x\otimes y)$ in the $(i,j)$ summand. This formula is
linear in $x$ and does not require $b$ or $y$ to be a cycle.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 5, printed p. 280, for product cells. The formula is given here for the
ordinary tensor of nonnegative chain complexes of modules over a commutative ring. -/
def slice (i j n : ℕ) (h : i + j = n) (b : (cochains (tensorObj K L)).X n) (y : L.X j) :
    K.X i ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom ((TensorProduct.mk R _ _).flip y) ≫ ιTensorObj K L i j n h ≫ b

lemma slice_apply (i j n : ℕ) (h : i + j = n) (b : (cochains (tensorObj K L)).X n) (y : L.X j)
    (x : K.X i) : slice K L i j n h b y x =
      ModuleCat.Hom.hom (A := (tensorObj K L).X n) (B := ModuleCat.of R R) b
        (cell K L i j n h x y) := rfl

lemma cocycle_kills {T : ChainComplex (ModuleCat.{u} R) ℕ} (n : ℕ) (b : (cochains T).cycles n)
    (z : T.X (n + 1)) : ModuleCat.Hom.hom (A := T.X n) (B := ModuleCat.of R R)
      ((cochains T).iCycles n b) (T.d (n + 1) n z) = 0 := by
  have e := ConcreteCategory.congr_hom ((cochains T).iCycles_d n (n + 1)) b
  change T.d (n + 1) n ≫ ((cochains T).iCycles n b : T.X n ⟶ ModuleCat.of R R) = 0 at e
  exact ConcreteCategory.congr_hom e z

end ChainComplex.RightSlant
