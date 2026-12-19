/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Return of half-integral quadratic units to the square-root order

## References

* R. B. Ash, [*A Course in Algebraic Number Theory*, Chapter 6](https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter6.pdf),
  §6.3, Problems 3–5, p. 7; [solutions](https://faculty.math.illinois.edu/~r-ash/Ant/AntSolutions.pdf), p. 8.
-/

namespace MetaMathlibExt

private abbrev B (d : ℤ) := QuadraticAlgebra ℤ d 1
private abbrev F (d : ZMod 2) := QuadraticAlgebra (ZMod 2) d 1
private def red (d : ℤ) : B d →+* F d :=
  QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod 2)) d 1

private lemma finite_test (d a b c e : ZMod 2)
    (h : (⟨a, b⟩ : F d) * ⟨c, e⟩ = 1) :
    (b=0 ↔ (⟨a,b⟩ : F d)=1) ∧ (b ≠ 0 → (⟨a,b⟩ : F d)^3 = 1) := by
  exact (show ∀ d a b c e : ZMod 2, (⟨a,b⟩ : F d)*⟨c,e⟩ = 1 →
    (b=0 ↔ (⟨a,b⟩ : F d)=1) ∧ (b ≠ 0 → (⟨a,b⟩ : F d)^3 = 1) by decide +kernel) d a b c e h

private lemma unit_test {d : ℤ} (u : (B d)ˣ) :
    let v := Units.map (red d).toMonoidHom u
    (Even (u.val.im) ↔ v=1) ∧ (¬Even (u.val.im) → v^3=1) := by
  let v := Units.map (red d).toMonoidHom u
  have h := finite_test _ v.val.re v.val.im v.inv.re v.inv.im v.val_inv
  change ((v.val.im=0 ↔ v.val=1) ∧ (v.val.im≠0 → v.val^3=1)) at h
  have he : Even u.val.im ↔ v.val.im=0 := by
    change Even u.val.im ↔ (u.val.im:ZMod 2)=0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact even_iff_two_dvd
  have H₁ : v.val=1 ↔ v=1 := ⟨fun h ↦ Units.ext h,fun h ↦ h ▸ rfl⟩
  exact ⟨he.trans (h.1.trans H₁),fun H ↦ Units.ext (h.2 (fun ht ↦ H (he.mpr ht)))⟩

/-- **Index-three return of a half-integral unit.** Write $\omega^2=\omega+d$ in an integral
quadratic order. If the $\omega$-coefficient of a unit $u$ is odd, the coefficient of $u^n$ is
even precisely for $3\mid n$, for every integer $n$. For $m=4d+1$ and
$\omega=(1+\sqrt m)/2$, even coefficient means membership in $\mathbb Z[\sqrt m]$.

Source: R. B. Ash, [*A Course in Algebraic Number Theory*, Chapter 6](https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter6.pdf),
§6.3, Problems 3–5, p. 7 and [solutions](https://faculty.math.illinois.edu/~r-ash/Ant/AntSolutions.pdf), p. 8.
The formulation for any unit in the indicated quadratic algebra is derived here by reduction
modulo two. -/
public theorem half_integral_unit_return {d : ℤ} (u : (QuadraticAlgebra ℤ d 1)ˣ)
    (hu : Odd u.val.im) (n : ℤ) : Even ((u^n).val.im) ↔ (3 : ℤ) ∣ n := by
  let f := Units.map (red d).toMonoidHom
  have h := unit_test u
  have hodd : ¬Even u.val.im := by obtain ⟨a,ha⟩ := hu; rintro ⟨b,hb⟩; omega
  have hne : f u ≠ 1 := fun h' ↦ hodd (h.1.mpr h')
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ho : orderOf (f u) = 3 := orderOf_eq_prime (h.2 hodd) hne
  calc
    Even ((u^n).val.im) ↔ f (u^n) = 1 := (unit_test _).1
    _ ↔ (f u)^n = 1 := by rw [map_zpow]
    _ ↔ _ := by rw [← orderOf_dvd_iff_zpow_eq_one,ho]; rfl

/-- **Cubes of $\omega$ at $m=5$ and of $1+\omega$ at $m=13$.** In the basis $(1,\omega)$ of
`QuadraticAlgebra ℤ 1 1` ($\omega^2=\omega+1$, $m=5$) and `QuadraticAlgebra ℤ 3 1`
($\omega^2=\omega+3$, $m=13$), $\omega^3=1+2\omega$ and $(1+\omega)^3=13+10\omega$; with
$\omega=(1+\sqrt m)/2$ these read $((1+\sqrt5)/2)^3=2+\sqrt5$ and
$((3+\sqrt{13})/2)^3=18+5\sqrt{13}$.

Source: R. B. Ash, [*A Course in Algebraic Number Theory*, Chapter 6](https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter6.pdf),
§6.3, Problem 5, p. 7 and [solution](https://faculty.math.illinois.edu/~r-ash/Ant/AntSolutions.pdf), p. 8. -/
public theorem quadratic_five_thirteen_unit_cubes :
    (⟨0,1⟩ : QuadraticAlgebra ℤ 1 1)^3 = ⟨1,2⟩ ∧
      (⟨1,1⟩ : QuadraticAlgebra ℤ 3 1)^3 = ⟨13,10⟩ := by decide

end MetaMathlibExt
