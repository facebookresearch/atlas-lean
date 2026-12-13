/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.MooreCollapse.Factor
import Mathlib.Tactic

/-!
# The signed mixed cycle and the upper square
-/

public noncomputable section
open CategoryTheory HomologicalComplex
open scoped TensorProduct MonoidalCategory
namespace ChainComplex.MooreCollapse
local notation "Ch" => ChainComplex (ModuleCat ℤ) ℕ
variable {K L : Ch}

abbrev productCell (i j k : ℕ) (e : i + j = k) (x : K.X i) (y : L.X j) :=
  ιTensorObj K L i j k e (x ⊗ₜ[ℤ] y)

private lemma scaleFirst {R X Y : Type*} [CommRing R] [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module R Y] (z : ℤ) (x : X) (y : Y) :
    (z • x) ⊗ₜ[R] y = z • (x ⊗ₜ[R] y) :=
  map_zsmul ((TensorProduct.mk R X Y).flip y).toAddMonoidHom z x

lemma cell_smul_left (i j k : ℕ) (e : i + j = k) (r : ℤ) (x : K.X i) (y : L.X j) :
    productCell i j k e (r • x) y = r • productCell i j k e x y :=
  (congrArg (ιTensorObj K L i j k e) (scaleFirst (R := ℤ) r x y)).trans
    (map_zsmul (ιTensorObj K L i j k e).hom.toAddMonoidHom r _)

lemma cell_smul_right (i j k : ℕ) (e : i + j = k) (r : ℤ) (x : K.X i) (y : L.X j) :
    productCell i j k e x (r • y) = r • productCell i j k e x y :=
  (congrArg (ιTensorObj K L i j k e) (map_zsmul
    ((TensorProduct.mk ℤ (K.X i) (L.X j) x).toAddMonoidHom) r y)).trans
    (map_zsmul (ιTensorObj K L i j k e).hom.toAddMonoidHom r _)

lemma cell_zero_left (i j k : ℕ) (e : i + j = k) (y : L.X j) :
    productCell (K := K) i j k e 0 y = 0 := by simp [productCell]

lemma cell_zero_right (i j k : ℕ) (e : i + j = k) (x : K.X i) :
    productCell (L := L) i j k e x 0 = 0 := by simp [productCell]

lemma cell_d (i j k : ℕ) (e : (i + 1) + (j + 1) = k + 1) (x : K.X (i + 1)) (y : L.X (j + 1)) :
    (tensorObj K L).d (k + 1) k (productCell (i + 1) (j + 1) _ e x y) =
      productCell i (j + 1) k (by omega) (K.d _ i x) y +
      (-1 : ℤ) ^ (i + 1) • productCell (i + 1) j k (by omega) x (L.d _ j y) := by
  have h := congrArg (fun f : (K.X (i+1) ⊗ L.X (j+1) : ModuleCat ℤ) ⟶ (tensorObj K L).X k =>
    f.hom (x ⊗ₜ[ℤ] y)) (ιTensorObj_comp_d_down_nat K L (i+1) (j+1) k e)
  exact h.trans (by simp only [Nat.succ_ne_zero, dite_false, Nat.add_one_sub_one, ModuleCat.hom_add,
    LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom,
    ModuleCat.hom_id, ModuleCat.hom_zsmul]; rfl)

lemma cell_map {K' L' : Ch} (f : K ⟶ K') (g : L ⟶ L') (i j k : ℕ) (e : i + j = k)
    (x : K.X i) (y : L.X j) :
    (tensorHom f g).f k (productCell i j k e x y) =
      productCell i j k e (f.f i x) (g.f j y) := by
  have h := ι_mapBifunctorMap f g (MonoidalCategory.curriedTensor _) (.down ℕ) i j k e
  exact (ConcreteCategory.congr_hom h (x ⊗ₜ[ℤ] y)).trans (by rfl)

variable (m n : ℕ)
local notation "M" => moore m n
abbrev square := tensorObj (moore m n) (moore m n)
abbrev landing := tensorObj (sphere n) (moore m n)
abbrev induced := tensorHom (collapse m n) (𝟙 (moore m n))
abbrev degree (n : ℕ) := (n + n) + 1
abbrev upperLeft :=
  productCell (K := M) (L := M) (n + 1) n (degree n) (by unfold degree; omega)
    (high m n) (low m n)
abbrev upperRight :=
  productCell (K := M) (L := M) n (n + 1) (degree n) (by unfold degree; omega)
    (low m n) (high m n)
abbrev topCell :=
  productCell (K := M) (L := M) (n + 1) (n + 1) (degree n + 1) (by unfold degree; omega)
  (high m n) (high m n)
abbrev bottomCell :=
  productCell (K := M) (L := M) n n (n + n) rfl (low m n) (low m n)
abbrev imageCell :=
  productCell (K := sphere n) (L := M) (n + 1) n (degree n) (by unfold degree; omega)
    (point n) (low m n)
abbrev imageTop :=
  productCell (K := sphere n) (L := M) (n + 1) (n + 1) (degree n + 1) (by unfold degree; omega)
  (point n) (high m n)

abbrev mixed := upperLeft m n + (-1 : ℤ) ^ (n + 1) • upperRight m n

private lemma left_d (hn : 0 < n) : (square m n).d (degree n) (n+n) (upperLeft m n) =
    (m : ℤ) • bottomCell m n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold upperLeft
  rw [cell_d (K := moore m (k+1)) (L := moore m (k+1)) (k+1) k
    ((k+1)+(k+1)) (by omega), d_high, d_low]
  rw [cell_smul_left, cell_zero_right]; change _ + (-1 : ℤ) ^ _ • (0 : (square m (k+1)).X _) = _
  rw [zsmul_zero, add_zero]

private lemma right_d (hn : 0 < n) : (square m n).d (degree n) (n+n) (upperRight m n) =
    (-1 : ℤ)^n • (m : ℤ) • bottomCell m n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold upperRight
  rw [cell_d (K := moore m (k+1)) (L := moore m (k+1)) k (k+1)
    ((k+1)+(k+1)) (by omega), d_low, d_high]
  rw [cell_zero_left, cell_smul_right, zero_add]

/-- **The signed mixed Moore tensor chain is a cycle.**
Let $a$ be the lower cell in degree $n>0$ and $b$ the upper cell, with $db=ma$.
The cycle $b\otimes a+(-1)^{n+1}a\otimes b$ has degree $2n+1$. Its multiple by
$(-1)^{n+1}m$ is the boundary of $b\otimes b$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 3, printed p. 280, with the mixed-cell calculation of Example 3B.4 on p. 272
and tensor sign on p. 273. The signed representative in these degrees is derived here. -/
lemma mixed_cycle (hn : 0 < n) : (square m n).d (degree n) (n+n) (mixed m n) = 0 := by
  change ((square m n).d _ _).hom (_ + (-1 : ℤ) ^ (n + 1) • _) = _
  rw [map_add, map_zsmul, left_d m n hn, right_d m n hn, smul_smul, smul_smul]
  simp [pow_succ, ← mul_pow]

lemma top_d : (square m n).d (degree n + 1) (degree n) (topCell m n) =
    ((-1 : ℤ) ^ (n + 1) * m) • mixed m n := by
  unfold topCell; rw [cell_d (K := M) (L := M) n n (degree n) (by unfold degree; omega), d_high]
  rw [cell_smul_left, cell_smul_right]
  change (m : ℤ) • upperRight m n + (-1 : ℤ) ^ (n + 1) • (m : ℤ) • upperLeft m n =
    ((-1 : ℤ) ^ (n + 1) * m) • (upperLeft m n + (-1 : ℤ) ^ (n + 1) • upperRight m n)
  rw [zsmul_add, ← mul_zsmul, ← mul_zsmul]
  have hs : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
  rw [show (-1 : ℤ) ^ (n + 1) * m * (-1 : ℤ) ^ (n + 1) = (m : ℤ) by calc
    _ = m * ((-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1)) := by ring
    _ = _ := by rw [hs, mul_one]]; abel

end ChainComplex.MooreCollapse
