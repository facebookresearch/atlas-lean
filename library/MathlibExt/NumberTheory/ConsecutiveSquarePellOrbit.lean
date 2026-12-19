/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
public import MathlibExt.NumberTheory.PellSixNormThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Equal sums of two and three consecutive squares

The linear change of variables reduces the equality to a norm-three Pell equation.
The orbit of $(3,1)$ under multiplication by $5+2\sqrt6$ is the part with plus sign and
nonnegative exponent of the description of all integer solutions in
`MetaMathlibExt.pell_six_norm_three_iff`; positivity rules out the other parts.

## References

* K. Conrad, *Pell's equation, I*, Theorem 6.5 and Example 6.6, p. 9,
  <https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn1.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **The norm-three Pell orbit.**
For a natural number $n$, write $(x_n,y_n)$ for the pair starting at $(3,1)$ when $n=0$
and updated by $(x,y)\mapsto(5x+12y,2x+5y)$ at each step.

Source: K. Conrad, *Pell's equation, I*, Example 6.6, p. 9,
<https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn1.pdf>. The recurrence iterates
the multiplication by $5+2\sqrt6$ used in the example. -/
@[expose] public def normThreeOrbit : ℕ → ℤ × ℤ
  | 0 => (3,1)
  | n+1 => let (x,y) := normThreeOrbit n; (5*x+12*y,2*x+5*y)

private lemma invariant (n : ℕ) :
    let (x,y) := normThreeOrbit n; 0 < x ∧ 0 < y ∧ x ^ 2 - 6 * y ^ 2 = 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain he : ∃ x y, normThreeOrbit n = (x,y) := ⟨_,_,rfl⟩
    obtain ⟨x,y,h⟩ := he; rw [h] at ih; rcases ih with ⟨hx,hy,he⟩
    simp only [normThreeOrbit,h]; refine ⟨by omega,by omega,?_⟩; linear_combination he

private lemma point_succ (k : ℤ) : MetaMathlibExt.pellSixNormThreePoint (false, k + 1) =
    (5 * (MetaMathlibExt.pellSixNormThreePoint (false, k)).1 +
        12 * (MetaMathlibExt.pellSixNormThreePoint (false, k)).2,
      2 * (MetaMathlibExt.pellSixNormThreePoint (false, k)).1 +
        5 * (MetaMathlibExt.pellSixNormThreePoint (false, k)).2) := by
  simp only [MetaMathlibExt.pellSixNormThreePoint, Bool.false_eq_true, ↓reduceIte, zpow_add_one,
    Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, Pell.Solution₁.x_mk, Pell.Solution₁.y_mk]
  congr 1 <;> ring

private lemma point_negSucc (n : ℕ) :
    MetaMathlibExt.pellSixNormThreePoint (false, Int.negSucc n) =
      ((MetaMathlibExt.pellSixNormThreePoint (false, n)).1,
        -(MetaMathlibExt.pellSixNormThreePoint (false, n)).2) := by
  simp only [MetaMathlibExt.pellSixNormThreePoint, Bool.false_eq_true, ↓reduceIte,
    Int.negSucc_eq, zpow_neg, zpow_add_one, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv,
    Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, Pell.Solution₁.x_mk, Pell.Solution₁.y_mk]
  congr 1 <;> ring

private lemma point_true (k : ℤ) : MetaMathlibExt.pellSixNormThreePoint (true, k) =
    (-(MetaMathlibExt.pellSixNormThreePoint (false, k)).1,
      -(MetaMathlibExt.pellSixNormThreePoint (false, k)).2) := by
  simp only [MetaMathlibExt.pellSixNormThreePoint, Bool.false_eq_true, ↓reduceIte,
    Pell.Solution₁.x_neg, Pell.Solution₁.y_neg]
  congr 1 <;> ring

/-- **The norm-three Pell orbit as signed powers.**
For every natural number $n$, the $n$-th term of `normThreeOrbit` equals
`MetaMathlibExt.pellSixNormThreePoint (false, n)`, the pair of integer coefficients of
$(3+\sqrt6)(5+2\sqrt6)^n$.

Source: derived here from the two definitions. -/
public theorem normThreeOrbit_eq_pellSixNormThreePoint (n : ℕ) :
    normThreeOrbit n = MetaMathlibExt.pellSixNormThreePoint (false, (n : ℤ)) := by
  induction n with
  | zero =>
    simp [normThreeOrbit, MetaMathlibExt.pellSixNormThreePoint]
  | succ n ih =>
    obtain ⟨x, y, h⟩ : ∃ x y, normThreeOrbit n = (x, y) := ⟨_, _, rfl⟩
    simp only [normThreeOrbit, h]
    rw [ih] at h
    rw [Nat.cast_succ, point_succ, h]

private lemma exhaustive (x y : ℤ) (hx : 0 < x) (hy : 0 < y) (h : x ^ 2 - 6 * y ^ 2 = 3) :
    ∃ n, normThreeOrbit n = (x, y) := by
  have pos (n : ℕ) : 0 < (MetaMathlibExt.pellSixNormThreePoint (false, n)).1 ∧
      0 < (MetaMathlibExt.pellSixNormThreePoint (false, n)).2 := by
    have hi := invariant n
    rw [normThreeOrbit_eq_pellSixNormThreePoint] at hi
    obtain ⟨u, v, huv⟩ : ∃ u v, MetaMathlibExt.pellSixNormThreePoint (false, n) = (u, v) :=
      ⟨_, _, rfl⟩
    rw [huv] at hi ⊢
    exact ⟨hi.1, hi.2.1⟩
  obtain ⟨⟨_ | _, n | n⟩, hp, -⟩ := (MetaMathlibExt.pell_six_norm_three_iff x y).mp h
  · exact ⟨n, (normThreeOrbit_eq_pellSixNormThreePoint n).trans hp⟩
  · rw [point_negSucc] at hp
    have hy' := congrArg Prod.snd hp
    have := (pos n).2
    simp only at hy'
    omega
  · rw [point_true] at hp
    have hx' := congrArg Prod.fst hp
    have := (pos n).1
    simp only [Int.ofNat_eq_natCast] at hx'
    omega
  · rw [point_true, point_negSucc] at hp
    have hx' := congrArg Prod.fst hp
    have := (pos n).1
    simp only at hx'
    omega

/-- **Classification of equal consecutive-square sums.**
For positive integers $a,b$, the sum of the squares of $a,a+1$ equals that of $b,b+1,b+2$
if and only if $(2a+1,b+1)$ is a positive-index term of the norm-three Pell orbit, starting
at $(3,1)$ and updated by $(x,y)\mapsto(5x+12y,2x+5y)$.

Source: K. Conrad, *Pell's equation, I*, Theorem 6.5 and Example 6.6, p. 9,
<https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn1.pdf>. K. Conrad, *Pell's
Equation, II*, §4, Example 4.1, p. 8 (not read; unverified), describes all integer solutions
of $x^2-6y^2=3$ as $\pm(3+\sqrt6)(5+2\sqrt6)^k$ with $k\in\mathbb Z$, formalized as
`MetaMathlibExt.pell_six_norm_three_iff`. That the positive solutions are exactly the terms of
the orbit of $(3,1)$ is derived here from it. -/
public theorem consecutive_squares_iff_pell_orbit {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    a^2+(a+1)^2 = b^2+(b+1)^2+(b+2)^2 ↔ ∃ n : ℕ, normThreeOrbit (n+1) = (2*a+1,b+1) := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := exhaustive (2*a+1) (b+1) (by omega) (by omega) (by linear_combination 2*h)
    cases n with
    | zero => change (3,1) = _ at hn; have := congrArg Prod.snd hn; simp at this; omega
    | succ n => exact ⟨n,hn⟩
  · rintro ⟨n,hn⟩; have h := invariant (n+1); rw [hn] at h
    obtain ⟨_,_,he⟩ := h; nlinarith [he]

end MathlibExt.NumberTheory
