/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice-segment subdivision and visibility

A Bézout linear form on a displacement vector evaluates to the gcd. Thus for a lattice point
at real parameter $t$ on the segment, $t$ times this gcd must be an integer. Conversely each
such parameter gives an integer point since the gcd divides both coordinates.

## References

* J. McKernan, UCSD Math 104B, Winter 2018, lecture 17, Definition 17.1 and Lemma 17.2,
  p. 1, <https://mathweb.ucsd.edu/~jmckerna/Teaching/17-18/Winter/104B/l_17.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **Lattice points on a closed segment.** These are precisely the integral translations of
$A$ by $t(B-A)$ for real $0\le t\le1$.

Source: J. McKernan, UCSD Math 104B, Winter 2018, lecture 17, Definition 17.1, p. 1,
<https://mathweb.ucsd.edu/~jmckerna/Teaching/17-18/Winter/104B/l_17.pdf>. -/
public def latticeSegment (A B : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {P | ∃ t ∈ Set.Icc (0 : ℝ) 1, ((P.1-A.1 : ℤ) : ℝ) = t * (B.1-A.1 : ℤ) ∧
    ((P.2-A.2 : ℤ) : ℝ) = t * (B.2-A.2 : ℤ)}

/-- **Lattice count on a segment.** For distinct integer endpoints $A,B$, the closed segment
contains exactly $1+\gcd(|B_x-A_x|,|B_y-A_y|)$ integer points.

Source: J. McKernan, UCSD Math 104B, Winter 2018, lecture 17, Lemma 17.2 and proof, p. 1,
<https://mathweb.ucsd.edu/~jmckerna/Teaching/17-18/Winter/104B/l_17.pdf>; the count $1+\gcd$ is derived here by the same primitive-step argument. -/
public theorem ncard_latticeSegment {A B : ℤ × ℤ} (hAB : A ≠ B) :
    (latticeSegment A B).ncard = Int.gcd (B.1-A.1) (B.2-A.2) + 1 := by
  let u := B.1-A.1
  let v := B.2-A.2
  let g := Int.gcd u v
  have hg : 0 < g := by
    by_contra! H
    have h0 : g = 0 := by omega
    have h1 := Int.gcd_dvd_left u v; have h2 := Int.gcd_dvd_right u v
    change (g : ℤ) ∣ u at h1; change (g : ℤ) ∣ v at h2
    simp only [h0, Nat.cast_zero, zero_dvd_iff] at h1 h2
    exact hAB (Prod.ext (by dsimp [u] at h1; omega) (by dsimp [v] at h2; omega))
  obtain ⟨i,hi⟩ := Int.gcd_dvd_left u v
  obtain ⟨j,hj⟩ := Int.gcd_dvd_right u v
  change u = (g : ℤ) * i at hi; change v = (g : ℤ) * j at hj
  let X := Int.gcdA u v
  let Y := Int.gcdB u v
  have bez : (g : ℤ) = u*X+v*Y := Int.gcd_eq_gcd_ab _ _
  have norm : i*X+j*Y = 1 := by
    apply mul_left_cancel₀ (show (g : ℤ) ≠ 0 by exact_mod_cast hg.ne')
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← hi, ← hj, mul_one, ← bez]
  let f (k : ℕ) : ℤ × ℤ := (A.1+k*i, A.2+k*j)
  have recov (k : ℕ) : ((f k).1-A.1)*X+((f k).2-A.2)*Y = k := by
    dsimp [f]; linear_combination (k : ℤ)*norm
  have H : Set.BijOn f (Set.Icc 0 g) (latticeSegment A B) := by
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      have hg' : (0 : ℝ) < g := by exact_mod_cast hg
      refine ⟨(k : ℝ)/g, ⟨by positivity, (div_le_one hg').mpr (by exact_mod_cast hk.2)⟩, ?_, ?_⟩
      · change (((A.1+k*i)-A.1 : ℤ) : ℝ) = _ * (u : ℝ); rw [hi]; push_cast; field_simp; ring
      · change (((A.2+k*j)-A.2 : ℤ) : ℝ) = _ * (v : ℝ); rw [hj]; push_cast; field_simp; ring
    · intro k _ l _ h
      have := congrArg (fun P : ℤ × ℤ ↦ (P.1-A.1)*X+(P.2-A.2)*Y) h
      change ((f k).1-A.1)*X+((f k).2-A.2)*Y = ((f l).1-A.1)*X+((f l).2-A.2)*Y at this
      rw [recov, recov] at this; exact_mod_cast this
    · rintro P ⟨t,ht,hx,hy⟩
      change ((P.1-A.1 : ℤ) : ℝ) = t * (u : ℝ) at hx
      change ((P.2-A.2 : ℤ) : ℝ) = t * (v : ℝ) at hy
      let k := (P.1-A.1)*X+(P.2-A.2)*Y
      have kr : (k : ℝ) = t*g := by
        dsimp only [k]; rw [Int.cast_add, Int.cast_mul, Int.cast_mul, hx, hy]
        have hr : (g : ℝ) = (u : ℝ)*X+(v : ℝ)*Y := by exact_mod_cast bez
        rw [hr]; ring
      have k0 : 0 ≤ k := by
        exact_mod_cast (show (0 : ℝ) ≤ k by rw [kr]; exact mul_nonneg ht.1 (by positivity))
      have kle : k ≤ g := by
        have H := mul_le_mul_of_nonneg_right ht.2 (Nat.cast_nonneg (α := ℝ) g)
        rw [one_mul, ← kr] at H; exact_mod_cast H
      refine ⟨k.toNat, ⟨by omega, by omega⟩, Prod.ext ?_ ?_⟩
      · change A.1+(k.toNat:ℤ)*i = P.1; rw [Int.toNat_of_nonneg k0]; apply Int.cast_injective (α:=ℝ)
        push_cast at hx ⊢; rw [kr]; rw [hi] at hx; push_cast at hx; linarith only [hx]
      · change A.2+(k.toNat:ℤ)*j = P.2; rw [Int.toNat_of_nonneg k0]; apply Int.cast_injective (α:=ℝ)
        push_cast at hy ⊢; rw [kr]; rw [hj] at hy; push_cast at hy; linarith only [hy]
  simpa [g,u,v] using H.ncard_eq.symm

/-- **Lattice visibility.** A segment between distinct lattice points has only its two endpoints
as lattice points, in the sense of cardinality two, exactly when its coordinate differences
are relatively prime.

Source: J. McKernan, UCSD Math 104B, Winter 2018, lecture 17, Lemma 17.2, p. 1,
<https://mathweb.ucsd.edu/~jmckerna/Teaching/17-18/Winter/104B/l_17.pdf>. -/
public theorem latticeSegment_visible_iff {A B : ℤ × ℤ} (h : A ≠ B) :
    (latticeSegment A B).ncard = 2 ↔ Int.gcd (B.1-A.1) (B.2-A.2) = 1 := by
  rw [ncard_latticeSegment h]; omega

end MathlibExt.NumberTheory
