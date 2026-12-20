/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Four positive-integer Diophantine problems of Wallis

## References

* F. Lemmermeyer, [*Elementary Number Theory*, Homework 3 solutions](http://www.fen.bilkent.edu.tr/~franz/nt/nthw03a.pdf),
  Spring 2005, problem 1, p. 1.
-/

namespace MetaMathlibExt

private lemma small_factor {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (h : a * b = c) : b ≤ c :=
  calc b=1*b := (one_mul b).symm
       _ ≤ a*b := mul_le_mul_of_nonneg_right (by omega) hb.le
       _ = c := h

/-- **The positive solutions to Wallis's four Diophantine challenges.**
Let $x,y$ be positive integers. The equation $x^2+12=y^4$ holds precisely at $(2,2)$, and
$x^4+9=y^2$ precisely at $(2,5)$. The difference $x^3-y^3$ is never $20$ and equals $19$
precisely at $(3,2)$.

Source: F. Lemmermeyer, [*Elementary Number Theory*, Homework 3 solutions](http://www.fen.bilkent.edu.tr/~franz/nt/nthw03a.pdf),
problem 1, p. 1, works out all four Wallis problems for positive integers. -/
public theorem wallis_four_positive_diophantine_challenges (x y : ℤ) (hx : 0 < x) (hy : 0 < y) :
    (x^2+12=y^4 ↔ x=2 ∧ y=2) ∧ (x^4+9=y^2 ↔ x=2 ∧ y=5) ∧
      x^3-y^3≠20 ∧ (x^3-y^3=19 ↔ x=3 ∧ y=2) := by
  let P (a b : ℤ) := (a^2+12=b^4 ↔ a=2 ∧ b=2) ∧ (a^4+9=b^2 ↔ a=2 ∧ b=5) ∧
    a^3-b^3≠20 ∧ (a^3-b^3=19 ↔ a=3 ∧ b=2)
  have tab : ∀ a b : Fin 21, 0<a.val → 0<b.val → P a.val b.val := by
    dsimp [P]; decide +kernel
  have small (X : x≤20) (Y : y≤20) : P x y := by
    have h := tab ⟨x.toNat,by omega⟩ ⟨y.toNat,by omega⟩
      (show 0 < x.toNat by omega) (show 0 < y.toNat by omega)
    simpa only [Int.toNat_of_nonneg hx.le,Int.toNat_of_nonneg hy.le] using h
  have xx : x≤x^2 := by nlinarith [mul_nonneg hx.le (show 0≤x-1 by omega)]
  have yy : y≤y^2 := by nlinarith [mul_nonneg hy.le (show 0≤y-1 by omega)]
  have quart (a b k : ℤ) (ha : 0<a) (hb : 0<b) (hk : 0<k) (h : a^2+k=b^4) : b^2+a≤k := by
    have he : (b^2-a)*(b^2+a)=k := by nlinarith
    apply small_factor _ (by positivity : 0<b^2+a) he
    by_contra! H; have := mul_nonpos_of_nonpos_of_nonneg H (show 0≤b^2+a by positivity); omega
  have cub (k : ℤ) (hk : 0<k) (h : x^3-y^3=k) : x≤k ∧ y≤k := by
    have he : (x-y)*(x^2+x*y+y^2)=k := by nlinarith
    have hs : 0<x^2+x*y+y^2 := by positivity
    have hh : 0<x-y := by by_contra! H; have := mul_nonpos_of_nonpos_of_nonneg H hs.le; omega
    have H := small_factor hh hs he; have := mul_pos hx hy; omega
  refine ⟨⟨fun h ↦ ?_,?_⟩,⟨fun h ↦ ?_,?_⟩,fun h ↦ ?_,⟨fun h ↦ ?_,?_⟩⟩
  · have := quart x y 12 hx hy (by decide) h; exact ((small (by omega) (by omega)).1).mp h
  · rintro ⟨rfl,rfl⟩; decide
  · have he : (y-x^2)*(y+x^2)=9 := by nlinarith
    have hp : 0<y+x^2 := by positivity
    have hpos : 0<y-x^2 := by
      by_contra! H; have := mul_nonpos_of_nonpos_of_nonneg H hp.le; omega
    have := small_factor hpos hp he; exact ((small (by omega) (by omega)).2.1).mp h
  · rintro ⟨rfl,rfl⟩; decide
  · obtain ⟨X,Y⟩ := cub 20 (by decide) h; exact (small X Y).2.2.1 h
  · obtain ⟨X,Y⟩ := cub 19 (by decide) h; exact ((small (by omega) (by omega)).2.2.2).mp h
  · rintro ⟨rfl,rfl⟩; decide

end MetaMathlibExt
