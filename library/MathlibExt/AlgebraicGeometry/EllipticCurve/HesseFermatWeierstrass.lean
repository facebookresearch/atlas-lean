/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A short Weierstrass model of the Fermat Hessian cubic

## References

* F. Lemmermeyer, [*Elliptic Curves*, Homework 3](http://www.fen.bilkent.edu.tr/~franz/ta/ehw03.pdf), problem 3, p. 1.
-/

namespace MetaMathlibExt
private abbrev V (K : Type*) := K × K × K
private def forward {K : Type*} [CommRing K] (p : V K) : V K :=
  let (x,y,z) := p
  let w := 2*x+y+z
  (-12*(x+3*w),36*(y-z),w)
private def backward {K : Type*} [Field K] (p : V K) : V K :=
  let (u,v,w) := p
  let x := -u/12-3*w
  (x,(w-2*x+v/36)/2,(w-2*x-v/36)/2)
private def transform {K : Type*} [Field K] (h6 : (6 : K) ≠ 0) : V K ≃ₗ[K] V K where
  toFun := forward
  invFun := backward
  map_add' := by rintro ⟨x,y,z⟩ ⟨a,b,c⟩; ext <;> dsimp [forward] <;> ring
  map_smul' := by rintro t ⟨x,y,z⟩; ext <;> dsimp [forward] <;> ring
  left_inv := by
    have h2 : (2 : K) ≠ 0 := fun h => h6 (by linear_combination 3 * h)
    have h12 : (12 : K) ≠ 0 := by
      rw [show (12 : K) = 2 * 6 by norm_num]; exact mul_ne_zero h2 h6
    have h36 : (36 : K) ≠ 0 := by
      rw [show (36 : K) = 6 * 6 by norm_num]; exact mul_ne_zero h6 h6
    rintro ⟨x,y,z⟩; ext <;> dsimp [forward,backward] <;> field_simp <;> ring
  right_inv := by
    have h2 : (2 : K) ≠ 0 := fun h => h6 (by linear_combination 3 * h)
    have h12 : (12 : K) ≠ 0 := by
      rw [show (12 : K) = 2 * 6 by norm_num]; exact mul_ne_zero h2 h6
    have h36 : (36 : K) ≠ 0 := by
      rw [show (36 : K) = 6 * 6 by norm_num]; exact mul_ne_zero h6 h6
    rintro ⟨x,y,z⟩; ext <;> dsimp [forward,backward] <;> field_simp <;> ring

/-- **The Fermat Hessian cubic has a rational flex and a short Weierstrass model.**
Write $F(x,y,z)=9x^3+y^3+z^3-6xyz$ in homogeneous coordinates over a field in which $6\neq0$,
that is, of characteristic neither $2$ nor $3$. Its partial derivatives vanish simultaneously
only at the zero vector. At $P=[0:1:-1]$ the gradient is $(6,3,3)$; on the tangent $2x+y+z=0$
the restriction of $F$ is $x^3$, so $P$ is a flex. An invertible linear map sends $P$ to
$[0:1:0]$, its tangent to $W=0$, and the cubic to $V^2W=U^3-4320UW^2-109296W^3$ in coordinates
$[U:V:W]$.

The hypothesis $6\neq0$ is an auto-param closed by `norm_num` in every field of characteristic
zero; the characteristic-zero case, over $\mathbb{Q}$ in particular, is a special case. It cannot be
dropped: in characteristic $2$ or $3$ the conclusion fails, since any linear map with the stated
coordinates sends $(1,0,0)$, respectively $(1,1,0)$, to $0$.

Source: posed as an exercise in F. Lemmermeyer, [*Elliptic Curves*, Homework 3](http://www.fen.bilkent.edu.tr/~franz/ta/ehw03.pdf), problem 3, p. 1.
The coefficients, transformation, and the formulation in characteristic not $2$ or $3$ are derived
here. -/
public theorem fermat_hesse_cubic_weierstrass (K : Type*) [Field K]
    (h6 : (6 : K) ≠ 0 := by norm_num) :
    let F (x y z : K) := 9*x^3+y^3+z^3-6*x*y*z
    let G (x y z : K) := (27*x^2-6*y*z,3*y^2-6*x*z,3*z^2-6*x*y)
    (∀ x y z, G x y z=(0,0,0) → (x,y,z)=(0,0,0)) ∧ G 0 1 (-1)=(6,3,3) ∧
      (∀ x y, F x y (-2*x-y)=x^3) ∧
      ∃ e : (K × K × K) ≃ₗ[K] (K × K × K), e (0,1,-1)=(0,72,0) ∧
        ∀ x y z, let (U,V,W) := e (x,y,z)
          W=2*x+y+z ∧ U= -12*(x+3*W) ∧ V=36*(y-z) ∧
            V^2*W-U^3+4320*U*W^2+109296*W^3=1728*F x y z := by
  have h3 : (3 : K) ≠ 0 := fun h => h6 (by linear_combination 2 * h)
  have h27 : (27 : K) ≠ 0 := by
    rw [show (27 : K) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 h3
  refine ⟨?_,by dsimp; norm_num,by intro x y; dsimp; ring,transform h6,?_,?_⟩
  · intro x y z h; obtain ⟨hx,hy,hz⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    have h' : 27*(x*y*z)^2=0 := by
      linear_combination 9*y^2*z^2*hx+6*y*z*(3*z^2*hy+6*x*z*hz)
    have h : (x*y*z)^2=0 := (mul_eq_zero.mp h').resolve_left h27
    rcases mul_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp h) with hh|hh
    · rcases mul_eq_zero.mp hh with rfl|rfl <;> simp_all
    · subst z; simp_all
  · change forward (0,1,(-1:K)) = _; ext <;> norm_num [forward]
  · intro x y z; dsimp [transform,forward]; exact ⟨rfl,rfl,rfl,by ring⟩

end MetaMathlibExt
