/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The explicit full level-three pair over a field

The lines $y=0$ and $y=x+B$ meet the specialized cubic with triple contact at the two
marked points. Equivalently, the tangent addition formulas double each point to its
negative. Their different abscissas then separate the two cyclic subgroups.

## References

* Brian Conrad, Math 248B, *Isogenies and level structures*, Theorem 4.1, Remark 4.2,
  and Lemma 4.8, pp. 9 and 12, <https://math.stanford.edu/~conrad/248BPage/handouts/level.pdf>.
-/

namespace MathlibExt.NumberTheory

open WeierstrassCurve Affine

private lemma independent {G : Type*} [AddCommGroup G] (P Q : G) (p0 : P ≠ 0) (q0 : Q ≠ 0)
    (pq : P ≠ Q) (pn : P ≠ -Q) (dp : P + P = -P) (dq : Q + Q = -Q) :
    ∃ f : ZMod 3 × ZMod 3 →+ G, Function.Injective f ∧ f (1,0)=P ∧ f (0,1)=Q := by
  let single (x : G) (h : x+x= -x) : ZMod 3 →+ G :=
    ZMod.lift 3 ⟨zmultiplesHom G x,by
      change ((3:ℕ):ℤ) • x = 0
      have z : (3:ℤ) • x = x+x+x := by abel
      rw [show ((3:ℕ):ℤ)=3 by decide,z,h,neg_add_cancel]⟩
  have one (x : G) (h : x+x= -x) : single x h 1=x := by
    change ZMod.lift 3 _ ((1:ℤ) : ZMod 3)=x; rw [ZMod.lift_coe]; exact one_zsmul x
  have two (x : G) (h : x+x= -x) : single x h 2= -x := by
    rw [show (2:ZMod 3)=1+1 by decide,map_add,one x h,h]
  let f := (single P dp).coprod (single Q dq)
  have ev (i j : ZMod 3) : f (i,j)=single P dp i+single Q dq j := rfl
  refine ⟨f,?_,by rw [ev,one P dp,map_zero,add_zero],by rw [ev,one Q dq,map_zero,zero_add]⟩
  apply (injective_iff_map_eq_zero f).mpr
  rintro ⟨i,j⟩ H; rw [ev] at H
  have cases3 (a : ZMod 3) : a=0 ∨ a=1 ∨ a=2 := by revert a; decide
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    simp only [map_zero,one,two,zero_add,add_zero] at H
  all_goals first | rfl | exact (q0 H).elim | exact (p0 H).elim |
    exfalso; first
    | exact q0 ((neg_eq_zero.mp H))
    | exact p0 ((neg_eq_zero.mp H))
    | exact pn (eq_neg_of_add_eq_zero_left H)
    | exact pq (by simpa only [neg_neg] using eq_neg_of_add_eq_zero_left H)
    | exact pq (neg_injective (eq_neg_of_add_eq_zero_left H))
    | exact pn (by simpa only [neg_neg] using congrArg Neg.neg (eq_neg_of_add_eq_zero_left H))

/-- **Two independent points of order three on Conrad's explicit level-three cubic.**
Over a field of characteristic different from three assume $B^3=(B+C)^3$, set
$a_1=3C-1$ and $a_3=-3C^2-B-3BC$, and suppose $C a_3^3(a_1^3-27a_3)\ne0$.
On $y^2+a_1xy+a_3y=x^3$, the points $(0,0)$ and $(C,B+C)$ are the standard generators
of an embedded copy of $(\mathbb Z/3\mathbb Z)^2$ in the rational point group.
The hypothesis $3\ne0$ mirrors the source's base ring $\mathbb Z[1/3]$. The proof does not use
it: in characteristic three the relation forces $C=0$.

Source: Brian Conrad, Math 248B, *Isogenies and level structures*, Lemma 4.8, p. 12,
<https://math.stanford.edu/~conrad/248BPage/handouts/level.pdf>. This is the field-valued
specialization of the explicit family, not the scheme-valued representability theorem. -/
public theorem explicit_level_three_pair (k : Type*) [Field k] [DecidableEq k] (B C : k)
    (_h₃ : (3 : k) ≠ 0) (rel : B ^ 3 = (B + C) ^ 3) :
    let u := 3*C-1; let v := -3*C^2-B-3*B*C
    let E : WeierstrassCurve.Affine k := ⟨u,0,v,0,0⟩
    C * v ^ 3 * (u ^ 3 - 27*v) ≠ 0 →
    ∃ (hp : E.Nonsingular 0 0) (hq : E.Nonsingular C (B+C)) (f : ZMod 3 × ZMod 3 →+ E.Point),
      Function.Injective f ∧ f (1,0) = .some 0 0 hp ∧ f (0,1) = .some C (B+C) hq := by
  intro u v E H
  have nz : C ≠ 0 := by rintro rfl; simp at H
  have vn : v ≠ 0 := by rintro h; simp [h] at H
  have discr : E.Δ ≠ 0 := by
    have eq : E.Δ=v^3*(u^3-27*v) := by simp [E,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]; ring
    rw [eq]; intro h; apply H; linear_combination C*h
  have hp : E.Nonsingular 0 0 := (E.equation_iff_nonsingular_of_Δ_ne_zero discr).mp
    (by simp [E,equation_iff'])
  have hq : E.Nonsingular C (B+C) := (E.equation_iff_nonsingular_of_Δ_ne_zero discr).mp (by
    rw [equation_iff']; dsimp [E,u,v]; linear_combination rel)
  let P : E.Point := .some 0 0 hp; let Q : E.Point := .some C (B+C) hq
  have tan : 3*C^2-u*(B+C)=(B+C)-E.negY C (B+C) := by dsimp [E,negY,u,v]; ring
  have diff : B+C≠E.negY C (B+C) := by
    intro he; rcases (nonsingular_iff' ..).mp hq |>.2 with h|h
    · apply h; dsimp [E] at *; linear_combination -tan - he
    · apply h; dsimp [negY,E] at he ⊢; linear_combination he
  have sP : E.slope 0 0 0 0=0 := by
    rw [slope_of_Y_ne rfl (by simpa [E,negY] using vn : 0≠E.negY 0 0)]; simp [E]
  have sQ : E.slope C C (B+C) (B+C)=1 := by
    rw [slope_of_Y_ne rfl diff]; apply (div_eq_iff (sub_ne_zero.mpr diff)).mpr
    simpa [E] using tan
  have dp : P+P= -P := by
    change Point.some _ _ hp + _ = _
    rw [Point.add_self_of_Y_ne' (by simpa [E,negY] using vn : 0≠E.negY 0 0)]
    congr 1; apply (Point.some.injEq ..).mpr; simp [sP,addX,negAddY,E]
  have dq : Q+Q= -Q := by
    change Point.some _ _ hq + _ = _; rw [Point.add_self_of_Y_ne' diff]
    congr 1; apply (Point.some.injEq ..).mpr; simp [sQ,addX,negAddY,E,u]; constructor <;> ring
  obtain ⟨f,inj,ep,eq⟩ := independent P Q (by simp [P]) (by simp [Q])
    (by simp [P,Q,nz,eq_comm]) (by simp [P,Q,Point.neg_some,nz,eq_comm]) dp dq
  exact ⟨hp,hq,f,inj,ep,eq⟩

end MathlibExt.NumberTheory
