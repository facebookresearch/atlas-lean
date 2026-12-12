/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import MathlibExt.GroupTheory.CommutatorWidthRatioKourovka16Problem8
public import MathlibExt.GroupTheory.OrientableSurfaceRelator
public import MathlibExt.LinearAlgebra.Matrix.RankAddGeneral
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Bool

/-!
# An alternating-matrix obstruction to shortening a surface boundary word

The first coordinate records exponent sums; the second remembers ordered pairs of
letters. On a commutator the second coordinate is the difference of two outer products.
This detects the surface relation before passing to the group in which it is killed.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.3, Exercise 12, printed p. 258.
-/

public noncomputable section

open Matrix
open scoped commutatorElement
open MathlibExt.GroupTheory.CommutatorWidthRatioKourovka16Problem8Wanted (IsProductOfCommutators)
open MathlibExt.GroupTheory.OneRelatorSurfaceGroupKourovka20Problem22Wanted
  (orientableSurfaceRelator)

namespace AlgebraicTopology.SurfaceWord

variable {α ι : Type*}

private structure PairData (ι : Type*) where
  v : ι → ℚ
  m : Matrix ι ι ℚ

private instance : Mul (PairData ι) := ⟨fun a b => ⟨a.v + b.v, a.m + b.m + vecMulVec a.v b.v⟩⟩
private instance : One (PairData ι) := ⟨⟨0, 0⟩⟩
private instance : Inv (PairData ι) := ⟨fun a => ⟨-a.v, -a.m + vecMulVec a.v a.v⟩⟩

private lemma pair_ext {a b : PairData ι} (v : a.v = b.v) (m : a.m = b.m) : a = b := by
  cases a; cases b; congr
@[local simp] private lemma mul_v (a b : PairData ι) : (a * b).v = a.v + b.v := rfl
@[local simp] private lemma mul_m (a b : PairData ι) :
    (a * b).m = a.m + b.m + vecMulVec a.v b.v := rfl
@[local simp] private lemma inv_v (a : PairData ι) : a⁻¹.v = -a.v := rfl
@[local simp] private lemma inv_m (a : PairData ι) : a⁻¹.m = -a.m + vecMulVec a.v a.v := rfl
@[local simp] private lemma one_v : (1 : PairData ι).v = 0 := rfl
@[local simp] private lemma one_m : (1 : PairData ι).m = 0 := rfl

private instance : Group (PairData ι) where
  mul_assoc a b c := by apply pair_ext <;> simp [add_vecMulVec, vecMulVec_add] <;> abel
  one_mul a := by apply pair_ext <;> simp
  mul_one a := by apply pair_ext <;> simp
  inv_mul_cancel a := by apply pair_ext <;> simp [neg_vecMulVec]

private def readWord (labels : α → ι → ℚ) : FreeGroup α →* PairData ι :=
  FreeGroup.lift fun x => ⟨labels x, 0⟩

/- These coordinates belong to the free group word, not to a quotient by the surface relation. -/
def exponent (labels : α → ι → ℚ) (w : FreeGroup α) := (readWord labels w).v
def area (labels : α → ι → ℚ) (w : FreeGroup α) := (readWord labels w).m

@[simp] theorem exponent_of (l : α → ι → ℚ) (a : α) : exponent l (FreeGroup.of a) = l a := by
  simp [exponent, readWord]

@[simp] theorem area_of (l : α → ι → ℚ) (a : α) : area l (FreeGroup.of a) = 0 := by
  simp [area, readWord]

theorem area_mul (l : α → ι → ℚ) (u v : FreeGroup α) :
    area l (u * v) = area l u + area l v + vecMulVec (exponent l u) (exponent l v) := by
  simp [area, exponent]

private lemma read_comm (a b : PairData ι) : ⁅a, b⁆ =
    ⟨0, vecMulVec a.v b.v - vecMulVec b.v a.v⟩ := by
  apply pair_ext <;> simp [commutatorElement_def, add_vecMulVec, vecMulVec_neg]; abel

/-- **A free-group commutator records an alternating matrix of rank at most two.**
Assign a finite-dimensional rational coordinate vector to each generator. The first coordinate adds
these vectors with the exponent signs. In the second coordinate, multiplication adds the
outer product of the first vector of the left factor with that of the right. A commutator
has first coordinate zero and second coordinate $uv^{\mathsf T}-vu^{\mathsf T}$, where
$u$ and $v$ are the first coordinates of its arguments.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.3, Exercise 12, p. 258, for the surface-word obstruction. This rational matrix detector
and its rank estimate are derived here. -/
theorem commutator_coordinates [Fintype ι] (l : α → ι → ℚ) (a b : FreeGroup α) :
    exponent l ⁅a, b⁆ = 0 ∧ area l ⁅a, b⁆ =
      vecMulVec (exponent l a) (exponent l b) - vecMulVec (exponent l b) (exponent l a) ∧
    (area l ⁅a, b⁆).rank ≤ 2 := by
  have h := (map_commutatorElement (readWord l) a b).trans (read_comm _ _)
  have e := congrArg PairData.m h
  refine ⟨congrArg PairData.v h, e, ?_⟩
  change ((readWord l ⁅a, b⁆).m).rank ≤ 2
  rw [e]; exact (rank_sub_le _ _).trans
    (Nat.add_le_add (rank_vecMulVec_le ..) (rank_vecMulVec_le ..))

private lemma list_coords [Fintype ι] (l : α → ι → ℚ) (s : List (FreeGroup α × FreeGroup α)) :
    let w := (s.map fun p => ⁅p.1, p.2⁆).prod
    exponent l w = 0 ∧ (area l w).rank ≤ 2 * s.length := by
  induction s with
  | nil => simp [exponent, area]
  | cons p s ih =>
    obtain ⟨a, b⟩ := p
    let v := (s.map fun p => ⁅p.1, p.2⁆).prod
    obtain ⟨h₁, h₂, h₃⟩ := commutator_coordinates l a b
    have m : area l (⁅a, b⁆ * v) = area l ⁅a, b⁆ + area l v := by
      rw [area_mul, h₁, zero_vecMulVec, add_zero]
    constructor
    · change exponent l (⁅a, b⁆ * v) = _; unfold exponent; rw [map_mul]
      exact (congrArg₂ (· + ·) h₁ ih.1).trans (zero_add _)
    · change (area l (⁅a, b⁆ * v)).rank ≤ 2 * (s.length + 1)
      rw [m]; have h := (rank_add_le (area l ⁅a, b⁆) (area l v)).trans (Nat.add_le_add h₃ ih.2)
      omega

/-- **Every expression by commutators bounds the rank of the second-order word matrix.**
For any rational vector labels in a finite coordinate space, a free word representable
by at most $m$ commutators has zero exponent vector and a second-order matrix of rank
at most $2m$. The factors of the commutators need not be letters or reduced subwords.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.3, Exercise 12, p. 258. The general lower bound for labeled free words is derived here. -/
theorem rank_bound [Fintype ι] (l : α → ι → ℚ) {m : ℕ} {w : FreeGroup α}
    (hw : IsProductOfCommutators m w) : exponent l w = 0 ∧ (area l w).rank ≤ 2 * m := by
  obtain ⟨s, hs, rfl⟩ := hw
  exact ⟨(list_coords l s).1, (list_coords l s).2.trans (Nat.mul_le_mul_left 2 hs)⟩

abbrev Labels (g : ℕ) := Fin g × Bool

/-- The standard orientable surface relator with the two generators of each handle
labelled by `false` and `true`. -/
abbrev boundary (g : ℕ) : FreeGroup (Labels g) :=
  FreeGroup.map (Sum.elim (fun i => (i, false)) (fun i => (i, true))) (orientableSurfaceRelator g)

/-- Relabelling the generators preserves the order of the handle commutators. -/
lemma boundary_eq (g : ℕ) : boundary g =
    (List.ofFn fun i : Fin g => ⁅FreeGroup.of (i, false), FreeGroup.of (i, true)⁆).prod := by
  simp [boundary, orientableSurfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def,
    commutatorElement_def]

private def axis {g : ℕ} (a : Labels g) : Labels g → ℚ := Pi.single a 1
private def central : Multiplicative (Matrix ι ι ℚ) →* PairData ι where
  toFun A := ⟨0, A.toAdd⟩
  map_one' := rfl
  map_mul' A B := pair_ext (zero_add _).symm (by simp)

private def block {g : ℕ} (i : Fin g) : Matrix (Labels g) (Labels g) ℚ :=
  vecMulVec (axis (i, false)) (axis (i, true)) - vecMulVec (axis (i, true)) (axis (i, false))

private lemma read_boundary (g : ℕ) : readWord axis (boundary g) =
    central (Multiplicative.ofAdd (∑ i : Fin g, block i)) := by
  let a (i : Fin g) := ⁅FreeGroup.of (i, false), FreeGroup.of (i, true)⁆
  have e (i : Fin g) : readWord axis (a i) = central (Multiplicative.ofAdd (block i)) := by
    dsimp only [a]; rw [map_commutatorElement, read_comm]
    simp only [readWord, FreeGroup.lift_apply_of]; rfl
  rw [boundary_eq]
  change readWord axis (List.ofFn a).prod = _
  rw [map_list_prod, List.map_ofFn]
  have eq : (readWord axis) ∘ a = central ∘ (fun i => Multiplicative.ofAdd (block i)) := funext e
  rw [eq, ← List.map_ofFn, ← map_list_prod]; congr 1
  apply Multiplicative.toAdd.injective; simp [Fin.prod_ofFn]

private def swap (g : ℕ) : Labels g ≃ Labels g :=
  (Equiv.refl (Fin g)).prodCongr Equiv.boolNot

private lemma rearrange (g : ℕ) : (∑ i : Fin g, block i).submatrix (Equiv.refl _) (swap g) =
    diagonal (fun x : Labels g => if x.2 then (-1 : ℚ) else 1) := by
  ext ⟨i, b⟩ ⟨j, c⟩
  change (∑ k : Fin g, block k) (i, b) (j, !c) = _
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j; cases b <;> cases c <;> simp [block, axis, vecMulVec_apply]
    · cases b <;> cases c <;> simp [block, axis, vecMulVec_apply, h, Ne.symm h]
  · intro k _ hk; cases b <;> simp [block, axis, vecMulVec_apply, Pi.single_apply, Ne.symm hk]
  · simp

private lemma boundary_matrix_rank (g : ℕ) : (∑ i : Fin g, block i).rank = 2 * g := by
  rw [← Matrix.rank_submatrix _ (Equiv.refl _) (swap g), rearrange, Matrix.rank_diagonal]
  have nz (x : Labels g) : (if x.2 then (-1 : ℚ) else 1) ≠ 0 := by split <;> norm_num
  calc
    _ = Fintype.card (Labels g) := Fintype.card_congr (Equiv.subtypeUnivEquiv nz)
    _ = _ := by simp [Labels, Nat.mul_comm]

/-- **A nonzero power of the genus boundary word requires at least one commutator per handle.**
In the free group on the two marked generators of each of $g$ handles, let $w$ be the
ordered product of their commutators. If a nonzero integer power of $w$ is a product
of at most $m$ commutators, then $g\le m$. This includes negative powers.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.3, Exercise 12, p. 258, for the first power. The obstruction for arbitrary nonzero
powers, without an assertion of sharpness for those powers, is derived here. -/
theorem genus_le_of_power {g m : ℕ} {d : ℤ} (hd : d ≠ 0)
    (h : IsProductOfCommutators m (boundary g ^ d)) : g ≤ m := by
  have b := (rank_bound (axis (g := g)) h).2
  have eq : area axis (boundary g ^ d) = (d : ℚ) • (∑ i : Fin g, block i) := by
    unfold area; rw [map_zpow, read_boundary, ← map_zpow]
    change (Multiplicative.ofAdd _ ^ d).toAdd = _
    rw [toAdd_zpow]; ext i j; simp
  rw [eq, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
    (by exact_mod_cast hd)), boundary_matrix_rank] at b; omega

/-- **The standard surface boundary word has commutator length exactly its genus.**
Let a free group have generators $a_i,b_i$ for $1\le i\le g$. Its word
$[a_1,b_1]\cdots[a_g,b_g]$ is a product of at most $m$ commutators exactly when $g\le m$.
The empty word of genus zero is included.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.3, Exercise 12, printed p. 258. -/
theorem boundary_iff (g m : ℕ) : IsProductOfCommutators m (boundary g) ↔ g ≤ m := by
  refine ⟨fun h => genus_le_of_power (d := 1) one_ne_zero (by simpa using h), fun h => ?_⟩
  refine ⟨List.ofFn (fun i : Fin g => (FreeGroup.of (i, false), FreeGroup.of (i, true))),
    by simpa using h, ?_⟩
  rw [List.map_ofFn, boundary_eq]; rfl

end AlgebraicTopology.SurfaceWord
