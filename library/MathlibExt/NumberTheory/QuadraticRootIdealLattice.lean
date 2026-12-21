/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Integral coordinates on quadratic root ideals

## References

* T. Weston, [*Algebraic Number Theory*](https://sites.google.com/view/taweston/home),
  Exercise 4.3, p. 100; Solution 4.3, p. 161.
-/

namespace MetaMathlibExt
open QuadraticAlgebra
private abbrev R (A B : ℤ) := QuadraticAlgebra ℤ A B
private abbrev v (A B m : ℤ) : R A B := ⟨m,1⟩

private def congrIdeal {A B m p : ℤ} (h : p ∣ m ^ 2 + B * m - A) : Ideal (R A B) where
  carrier := {x | p ∣ x.re-m*x.im}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change p ∣ x.re-m*x.im at hx; change p ∣ y.re-m*y.im at hy
    change p ∣ (x+y).re-m*(x+y).im
    convert dvd_add hx hy using 1; simp; ring
  smul_mem' := by
    intro x y hy; change p ∣ (x*y).re-m*(x*y).im
    change p ∣ y.re-m*y.im at hy
    convert dvd_sub (hy.mul_left (x.re-m*x.im)) ((h.mul_right x.im).mul_right y.im) using 1
    simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]; ring

private lemma coords (A B m p a b : ℤ) :
    ((a:R A B)*p+(b:R A B)*v A B m) = ⟨a*p+b*m,b⟩ := by
  ext <;> simp [v]

/-- **An integral lattice basis for a quadratic root ideal.**
Let $A,B,m,p$ be integers with $p>0$ and $p\mid m^2+Bm-A$. In the order
$R=\mathbb Z[\omega]$ defined by $\omega^2=A+B\omega$, the ideal $I=(p,m+\omega)$ consists
of the elements $x+y\omega$ with $p\mid x-my$. Each element of $I$ has a unique expression
$a p+b(m+\omega)$ with $a,b\in\mathbb Z$.

Source: T. Weston, [*Algebraic Number Theory*](https://sites.google.com/view/taweston/home),
Exercise 4.3, p. 100, and Solution 4.3, p. 161. The arbitrary integral quadratic algebra and
positive modulus formulation is derived here from the root congruence. -/
public theorem quadratic_root_ideal_lattice_basis {A B m p : ℤ} (hp : 0 < p)
    (h : p ∣ m ^ 2 + B * m - A) (x : QuadraticAlgebra ℤ A B) :
    let I := Ideal.span {(p : QuadraticAlgebra ℤ A B), (m : QuadraticAlgebra ℤ A B)+omega}
    (x ∈ I ↔ p ∣ x.re-m*x.im) ∧
      (x ∈ I → ∃! c : ℤ × ℤ, x = (c.1 : QuadraticAlgebra ℤ A B)*(p : QuadraticAlgebra ℤ A B) +
        (c.2 : QuadraticAlgebra ℤ A B)*((m : QuadraticAlgebra ℤ A B)+omega)) := by
  have he : (m:R A B)+omega = v A B m := by ext <;> simp
  let I := Ideal.span {(p:R A B),v A B m}
  have hle : I ≤ congrIdeal h := by
    apply Ideal.span_le.mpr; intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl|hh
    · change p ∣ (p:R A B).re-m*(p:R A B).im; simp
    · obtain rfl := Set.mem_singleton_iff.mp hh; change p ∣ m-m*1; simp
  have mem (a b : ℤ) : (a:R A B)*p+(b:R A B)*v A B m ∈ I :=
    I.add_mem (I.mul_mem_left _ (Ideal.subset_span (by simp)))
      (I.mul_mem_left _ (Ideal.subset_span (by simp)))
  have reconstruct {y : R A B} (hy : p ∣ y.re-m*y.im) : ∃ a b : ℤ,
      y=(a:R A B)*p+(b:R A B)*v A B m := by
    obtain ⟨a,ha⟩ := hy; exact ⟨a,y.im,by rw [coords]; ext <;> dsimp; linarith⟩
  dsimp only; rw [he]
  refine ⟨⟨hle (x := x),fun hx ↦ ?_⟩,fun hx ↦ ?_⟩
  · obtain ⟨a,b,he'⟩ := reconstruct hx; rw [he']; exact mem a b
  · obtain ⟨a,b,he'⟩ := reconstruct (hle hx)
    refine ⟨(a,b),he',?_⟩; rintro ⟨c,d⟩ hc
    rw [he',coords,coords] at hc
    have him := congrArg QuadraticAlgebra.im hc; change b=d at him; subst d
    have hre := congrArg QuadraticAlgebra.re hc; change a*p+b*m=c*p+b*m at hre
    have hac := mul_right_cancel₀ hp.ne' (add_right_cancel hre)
    exact Prod.ext hac.symm rfl

end MetaMathlibExt
