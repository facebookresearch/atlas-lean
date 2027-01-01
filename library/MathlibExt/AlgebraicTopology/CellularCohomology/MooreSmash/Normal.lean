/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularCohomology.MooreSmash.Bockstein
import Mathlib.Tactic

/-!
# Free coordinates for the image and kernel of the Bockstein
-/

public noncomputable section
namespace CellularCohomology.MooreSmash
variable {A : Type} [AddCommGroup A] (n k j : ℕ)

abbrev pack (z : Co A k j) : Co A (k + 1) (j + 1) := Sum.elim ((-1 : ℤ) ^ n • diff n k j z) z

abbrev packed : Co A k j →+ Co A (k + 1) (j + 1) := AddMonoidHom.mk' (pack n k j) (by
  intro x y; funext t; rcases t with a | b
  · change (-1 : ℤ) ^ n • diff n k j (x+y) a = _; rw [diff_add]; exact zsmul_add ..
  · rfl)

def insertLower (k : ℕ) : (j : ℕ) → Co A k j → Co A (k + 1) j
  | 0, z => z
  | _ + 1, z => Sum.elim z 0

lemma diff_insert (z : Co A k j) : diff n (k + 1) j (insertLower k j z) = pack n k j z := by
  cases j with
  | zero => rfl
  | succ j =>
    funext t; rcases t with a | b
    · rfl
    · change z b - (-1 : ℤ) ^ n • operator n k j (0 : Co A k j) b = z b
      rw [map_zero]; simp

lemma closed_pack (z : Co A k j) : diff n (k + 1) (j + 1) (pack n k j z) = 0 := by
  rw [← diff_insert, square_zero]

lemma closed_first (x : Co A (k + 1) 0) : diff n (k + 1) 0 x = 0 ↔ x = 0 := by
  constructor
  · intro h; exact funext fun a => congrFun h (.inr a)
  · rintro rfl; exact (operator n (k + 1) 0).map_zero

/-- **The reduced Bockstein kernel of a Moore smash power equals its image.**
For $p>0$, in a positive smash power with $k+1$ factors, a modulo-$p$ cochain in excess degree
$j+1$ is Bockstein-closed exactly when it has the form $((-1)^nDz,z)$. Its upper-first part $z$ is
arbitrary on the $j$-upper words in the last $k$ factors. Every such cochain is an image from
excess degree $j$; the kernel in excess degree zero is zero.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.E, Exercise 3, printed p. 310. The coordinate statement for the signed operator with
arbitrary additive coefficients is derived here. -/
theorem closed_iff (x : Co A (k + 1) (j + 1)) :
    diff n (k + 1) (j + 1) x = 0 ↔ x = pack n k j (x ∘ Sum.inr) := by
  constructor
  · intro h; funext t; rcases t with a | b
    · exact sub_eq_zero.mp (congrFun h (.inr a))
    · rfl
  · intro h; exact h ▸ closed_pack n k j (x ∘ Sum.inr)

lemma beta_exact (p : ℕ) (hp : 0 < p) : Function.Exact
    (beta p n (k + 1) j hp) (beta p n (k + 1) (j + 1) hp) := by
  intro x; constructor
  · intro hx
    let t := (modCoord p n (k + 1) (j + 1)).hom x
    have ht : diff n (k + 1) (j + 1) t = 0 := (beta_read p n (k + 1) (j + 1) hp x).symm.trans
      ((congrArg (modCoord p n (k + 1) (j + 2)).hom hx).trans (map_zero _))
    let v := insertLower k j (t ∘ Sum.inr)
    refine ⟨(modCoord p n (k + 1) j).inv v, ?_⟩
    apply (modCoord p n (k + 1) (j + 1)).toLinearEquiv.injective
    apply (beta_read ..).trans; rw [CategoryTheory.Iso.inv_hom_id_apply]
    exact (diff_insert ..).trans ((closed_iff n k j t).mp ht).symm
  · rintro ⟨y, rfl⟩; apply (modCoord p n (k + 1) (j + 2)).toLinearEquiv.injective
    change (modCoord p n (k + 1) (j + 2)).hom
      (beta p n (k + 1) (j + 1) hp (beta p n (k + 1) j hp y)) = _
    rw [beta_read, beta_read, square_zero]; exact (map_zero _).symm

end CellularCohomology.MooreSmash
