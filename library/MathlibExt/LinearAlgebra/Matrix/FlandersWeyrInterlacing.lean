/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Flanders's interlacing inequalities at zero

The increase in nullity between two consecutive powers of a matrix counts the new directions
killed at that power. Reversing the order of two rectangular factors bounds these increases with
a shift of one. The argument uses inclusions of images and rank–nullity, without choosing a
Jordan basis.
-/

public section

open Module LinearMap

namespace Matrix
namespace Flanders

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]

-- Enlarging the domain subspace cannot decrease the dimension lost by applying a fixed map.
private lemma loss_mono (u : V →ₗ[K] W) {P Q : Submodule K V} (h : P ≤ Q) :
    finrank K P + finrank K (Q.map u) ≤ finrank K Q + finrank K (P.map u) := by
  let a := u.domRestrict P
  let b := u.domRestrict Q
  let i : ker a →ₗ[K] ker b := {
    toFun x := ⟨⟨x.val.val, h x.val.property⟩, x.property⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hi : Function.Injective i := fun x y e => Subtype.ext (Subtype.ext
    (congrArg (fun z : ker b => z.val.val) e))
  have hle := i.finrank_le_finrank_of_injective hi
  have ha := a.finrank_range_add_finrank_ker
  have hb := b.finrank_range_add_finrank_ker
  rw [show range a = P.map u from range_domRestrict ..] at ha
  rw [show range b = Q.map u from range_domRestrict ..] at hb
  omega

private lemma next_image {E : Type*} [AddCommGroup E] [Module K E] (T : End K E) (j : ℕ) :
    (range (T ^ j)).map T = range (T ^ (j + 1)) := by
  rw [pow_succ']; exact (range_comp _ _).symm

variable [FiniteDimensional K W]

private lemma one_side (f : V →ₗ[K] W) (g : W →ₗ[K] V) (j : ℕ) :
    let T := f ∘ₗ g
    let S := g ∘ₗ f
    finrank K (ker (T ^ (j + 2))) - finrank K (ker (T ^ (j + 1))) ≤
      finrank K (ker (S ^ (j + 1))) - finrank K (ker (S ^ j)) := by
  intro T S
  have commute_pow (k : ℕ) (v : V) : (T ^ k) (f v) = f ((S ^ k) v) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ' S, mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl
  let Q := range (S ^ j)
  have hp : range (T ^ (j + 1)) ≤ Q.map f := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(S ^ j) (g x), mem_range_self _ _, ?_⟩
    rw [pow_succ, mul_apply_eq_comp]; exact (commute_pow j (g x)).symm
  have hs : range (S ^ (j + 1)) ≤ Q := by
    rw [pow_succ]; exact range_comp_le_range _ _
  have swap : (Q.map f).map T = (range (S ^ (j + 1))).map f := by
    rw [← next_image, ← Submodule.map_comp, ← Submodule.map_comp]; rfl
  -- First bound the loss under T by its loss on f(Q); then bound that by the loss under S on Q.
  have h₁ := loss_mono T hp
  rw [next_image, swap] at h₁
  have h₂ := loss_mono f hs
  have r₁ := (T ^ (j + 2)).finrank_range_add_finrank_ker
  have r₂ := (T ^ (j + 1)).finrank_range_add_finrank_ker
  have r₃ := (S ^ (j + 1)).finrank_range_add_finrank_ker
  have r₄ := (S ^ j).finrank_range_add_finrank_ker
  change finrank K (range (T ^ (j + 1))) + finrank K ((range (S ^ (j + 1))).map f) ≤
    finrank K (Q.map f) + finrank K (range (T ^ (j + 2))) at h₁
  dsimp only [Q] at h₁ h₂
  omega

private lemma nullity_pow {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m K) (j : ℕ) :
    finrank K (ker ((M ^ j).mulVecLin)) = finrank K (ker (M.mulVecLin ^ j)) := by
  have h : (M ^ j).mulVecLin = M.mulVecLin ^ j := by
    induction j with
    | zero => rw [pow_zero, pow_zero, mulVecLin_one]; rfl
    | succ j ih => rw [pow_succ, pow_succ M.mulVecLin, mulVecLin_mul, ih]; rfl
  exact congrArg (fun u : End K (m → K) => finrank K (ker u)) h

private lemma matrix_side {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K) (j : ℕ) :
    finrank K (ker (((A * B) ^ (j + 2)).mulVecLin)) -
      finrank K (ker (((A * B) ^ (j + 1)).mulVecLin)) ≤
    finrank K (ker (((B * A) ^ (j + 1)).mulVecLin)) -
      finrank K (ker (((B * A) ^ j).mulVecLin)) := by
  rw [nullity_pow (A * B) (j + 2), nullity_pow (A * B) (j + 1),
    nullity_pow (B * A) (j + 1), nullity_pow (B * A) j, mulVecLin_mul, mulVecLin_mul]
  exact one_side A.mulVecLin B.mulVecLin j

end Flanders

/-- **Flanders's zero-eigenvalue Weyr interlacing for two products.** Let $A$ and $B$ be
rectangular matrices over a field for which both $AB$ and $BA$ are square. Write
$w_j(T)=\dim\ker(T^j)-\dim\ker(T^{j-1})$ for $j\ge1$. Then $w_{j+1}(AB)\le w_j(BA)$ and
$w_{j+1}(BA)\le w_j(AB)$ for every $j\ge1$.

Source: R. A. Lippert and G. Strang, *The Jordan forms of AB and BA*, Electron. J. Linear
Algebra 18 (2009), 281–288 (https://doi.org/10.13001/1081-3810.1313), Theorem 2.1, (2.2),
p. 283, and the zero-eigenvalue clause of Theorem 3.1, p. 284
(https://journals.uwyo.edu/index.php/ela/article/download/627/627#page=3). The latter states
the inequalities over an arbitrary field. The empty-index cases are derived here. -/
theorem zero_weyr_interlacing_mul_comm {K m n : Type*} [Field K] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n K) (B : Matrix n m K) (k : ℕ) :
    let a (j : ℕ) := finrank K (ker (((A * B) ^ j).mulVecLin))
    let b (j : ℕ) := finrank K (ker (((B * A) ^ j).mulVecLin))
    a (k + 2) - a (k + 1) ≤ b (k + 1) - b k ∧
      b (k + 2) - b (k + 1) ≤ a (k + 1) - a k :=
  ⟨Flanders.matrix_side A B k, Flanders.matrix_side B A k⟩

end Matrix
