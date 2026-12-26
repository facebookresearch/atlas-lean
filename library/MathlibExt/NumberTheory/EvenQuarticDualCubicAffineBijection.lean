/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # The even quartic chart of the dual cubic in two-isogeny descent -/

namespace MetaMathlibExt

/-- **The even quartic is a rational affine chart of the dual cubic.**
For rational $a,b$ with $b(a^2-4b)\ne0$, put $x=2m^2+2n+a$ and $y=2mx$.
These formulas give a bijection from the rational solutions $(n,m)$ of $n^2=m^4+am^2+b$ onto
the rational solutions $(x,y)$ of $y^2=x(x^2-2ax+a^2-4b)$ with $x\ne0$. The inverse takes
$m=y/(2x)$ and $n=(x-a)/2-m^2$.

Source: F. Lemmermeyer, [*Elliptic Curves*, Lecture 23](http://www.fen.bilkent.edu.tr/~franz/ta/ta23.pdf),
§2, Proposition 2, p. 3. The source states this for integers $a,b$ (equation (1)); its
computation does not use integrality and applies verbatim to rational $a,b$. -/
public theorem even_quartic_dual_cubic_affine_bijection (a b : ℚ) (h : b * (a ^ 2 - 4 * b) ≠ 0) :
    let T := {p : ℚ × ℚ // p.1 ^ 2 = p.2 ^ 4 + a * p.2 ^ 2 + b}
    let C := {p : ℚ × ℚ // p.2 ^ 2 = p.1 * (p.1 ^ 2 - 2 * a * p.1 + a ^ 2 - 4 * b) ∧ p.1 ≠ 0}
    ∃ e : T ≃ C, (∀ p, (e p).val = let x := 2 * p.val.2 ^ 2 + 2 * p.val.1 + a;
      (x, 2 * p.val.2 * x)) ∧ ∀ p, (e.symm p).val = let m := p.val.2 / (2 * p.val.1);
        ((p.val.1 - a) / 2 - m ^ 2, m) := by
  dsimp only
  let f (p : ℚ × ℚ) := 2*p.2^2+2*p.1+a
  let g (p : ℚ × ℚ) := p.2/(2*p.1)
  have nonzero (n m : ℚ) (hn : n^2=m^4+a*m^2+b) : f (n,m) ≠ 0 := by
    intro H; apply h; dsimp [f] at H; linear_combination b*((2*m^2+a-2*n)*H+4*hn)
  refine ⟨{ toFun := fun ⟨(n,m),hn⟩ ↦ ⟨(f (n,m),2*m*f (n,m)),?_,nonzero n m hn⟩
            invFun := fun ⟨(x,y),hy⟩ ↦ ⟨((x-a)/2-g (x,y)^2,g (x,y)),?_⟩
            left_inv := ?_
            right_inv := ?_ },fun _ ↦ rfl,fun _ ↦ rfl⟩
  · dsimp [f] at *; linear_combination -4*(2*m^2+2*n+a)*hn
  · obtain ⟨eq,ne⟩ := hy; dsimp [g] at *; field_simp; linear_combination -4*x^3*eq
  · rintro ⟨⟨n,m⟩,hn⟩; apply Subtype.ext; dsimp only [g,Prod.fst,Prod.snd]
    rw [show 2*m*f (n,m)/(2*f (n,m))=m by field_simp [nonzero n m hn]]
    apply Prod.ext <;> dsimp [f]; ring
  · rintro ⟨⟨x,y⟩,hy,ne⟩; apply Subtype.ext; dsimp only [f,g,Prod.fst,Prod.snd]
    apply Prod.ext <;> dsimp <;> field_simp <;> ring

end MetaMathlibExt
