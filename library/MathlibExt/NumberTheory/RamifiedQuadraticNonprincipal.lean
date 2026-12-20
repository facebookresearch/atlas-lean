/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Integral
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Rat.Squarefree
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# A nonprincipal ramified ideal in imaginary quadratic fields

An integral unit has norm one. The integral trace and the squarefree radicand exclude the
extra units of the Gaussian and Eisenstein fields. Squaring a supposed generator of the
ramified ideal would therefore give the rational prime up to sign.

## References

* Keith Conrad, *A non-free relative integral extension*, Corollary 2.7, p. 4,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/notfree.pdf>.
-/

namespace MathlibExt.NumberTheory

open QuadraticAlgebra

private abbrev F (D : ℕ) := QuadraticAlgebra ℚ (-(D : ℚ)) 0
private abbrev O (D : ℕ) := integralClosure ℤ (F D)
private lemma signs {D : ℕ} (hD : 3 < D) (hs : Squarefree D) (u : (O D)ˣ) :
    (u.val : F D) = 1 ∨ (u.val : F D) = -1 := by
  let z : F D := u.val; let w : F D := u.inv
  have zw : z * w = 1 := congrArg Subtype.val u.val_inv
  obtain ⟨a, ha⟩ := norm_mem_range_of_isIntegral u.val.property
  obtain ⟨b, hb⟩ := norm_mem_range_of_isIntegral u.inv.property
  change (a : ℚ) = z.norm at ha; change (b : ℚ) = w.norm at hb
  have hab : a * b = 1 := by
    exact_mod_cast (show (a : ℚ) * b = 1 by rw [ha, hb, ← map_mul, zw, map_one])
  have hpos (v : F D) : 0 ≤ v.norm := by
    rw [norm_def]
    nlinarith [sq_nonneg v.re, mul_nonneg (Nat.cast_nonneg (α := ℚ) D) (sq_nonneg v.im)]
  have hn : z.norm = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hab with H | H
    · rw [← ha, H.1]; norm_num
    · have := hpos z; rw [← ha, H.1] at this; norm_num at this
  obtain ⟨t, ht⟩ := trace_mem_range_of_isIntegral u.val.property
  change (t : ℚ) = trace z at ht; rw [trace_def, zero_mul, add_zero] at ht
  have E : (t : ℚ) ^ 2 + (2 * z.im) ^ 2 * D = 4 := by
    rw [ht]; rw [norm_def] at hn; linear_combination 4 * hn
  have pos := mul_nonneg (sq_nonneg (2 * z.im)) (Nat.cast_nonneg (α := ℚ) D)
  have tlim : t ^ 2 ≤ 4 := by exact_mod_cast (show (t : ℚ) ^ 2 ≤ 4 by linarith)
  have H (v : ℤ) (hv : Squarefree v) (lt : v < D) (eq : (2 * z.im) ^ 2 * D = v) : False := by
    have small := Rat.sq_mul_squarefree_unique hv
      (Int.squarefree_natCast.mpr hs) 1 (2 * z.im) one_ne_zero
      (by push_cast; simpa using eq.symm)
    omega
  have im : z.im = 0 := by
    have htlim : -2 ≤ t ∧ t ≤ 2 := by constructor <;> nlinarith
    obtain ⟨tl, tu⟩ := htlim
    interval_cases t
    · norm_num at E; have : (D : ℚ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
      grind
    · exact False.elim
        (H 3 Int.prime_three.squarefree (by omega) (by norm_num at E ⊢; linarith))
    · have small := Rat.sq_mul_squarefree_unique (d₁ := 1) squarefree_one
        (Int.squarefree_natCast.mpr hs) 2 (2 * z.im) (by norm_num)
        (by push_cast; norm_num at E ⊢; linarith)
      omega
    · exact False.elim
        (H 3 Int.prime_three.squarefree (by omega) (by norm_num at E ⊢; linarith))
    · norm_num at E; have : (D : ℚ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
      grind
  rw [norm_def, im] at hn
  have re : z.re = 1 ∨ z.re = -1 := by apply eq_or_eq_neg_of_sq_eq_sq; nlinarith
  rcases re with h | h
  · left; change z = 1; ext <;> simp [h, im]
  · right; change z = -1; ext <;> simp [h, im]

private lemma pairSquare (d q : ℕ) (hc : q.Coprime d) {R : Type*} [CommRing R] (w : R)
    (hw : w * w = -(d : R) * q) :
    (Ideal.span ({(q : R), w} : Set R)) ^ 2 = Ideal.span {(q : R)} := by
  let I := Ideal.span ({(q : R), w} : Set R)
  have qI : (q : R) ∈ I := Ideal.subset_span (by simp)
  have wI : w ∈ I := Ideal.subset_span (by simp)
  apply le_antisymm
  · rw [sq, Ideal.span_pair_mul_span_pair, Ideal.span_le]; intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    change x ∈ Ideal.span {(q : R)}; rw [Ideal.mem_span_singleton]
    rcases hx with rfl | rfl | rfl | rfl
    · exact dvd_mul_right ..
    · exact dvd_mul_right ..
    · exact dvd_mul_left ..
    · rw [hw]; exact dvd_mul_left ..
  · rw [Ideal.span_singleton_le_iff_mem, sq]; change (q : R) ∈ I * I
    have f := Ideal.mul_mem_mul qI qI; have g := Ideal.mul_mem_mul wI wI
    rw [hw] at g
    obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.mpr hc : IsCoprime (q : ℤ) (d : ℤ))
    have bez : (a : R) * q + (b : R) * d = 1 := by
      simpa only [map_add, map_mul, map_natCast, map_one, Int.coe_castRingHom] using
        congrArg (Int.castRingHom R) hab
    convert (I * I).sub_mem ((I * I).mul_mem_left (a : R) f) ((I * I).mul_mem_left (b : R) g)
      using 1
    linear_combination -(q : R) * bez

/-- **A nonprincipal ramified ideal in an imaginary quadratic integer ring.**
Let $d\ge2$ be squarefree and let $q\equiv3\bmod4$ be a prime not dividing $d$.
In the full ring of integers of $\mathbb Q(\sqrt{-dq})$, the ideal generated by $q$ and
$\sqrt{-dq}$ has square $(q)$ but is not principal. Thus this ring is not a PID.

Source: Keith Conrad, *A non-free relative integral extension*, Corollary 2.7, second proof
and equation (2.6), p. 4, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/notfree.pdf>. -/
public theorem ramified_quadratic_nonprincipal (d q : ℕ) (hd : 2 ≤ d) (hs : Squarefree d)
    (hp : q.Prime) (hq : q % 4 = 3) (hc : ¬ q ∣ d) :
    let K := QuadraticAlgebra ℚ (-((d * q : ℕ) : ℚ)) 0
    let A := integralClosure ℤ K
    let w : A := ⟨ω, isIntegral_omega ⟨-((d * q : ℕ) : ℤ), by simp⟩ ⟨0, by simp⟩⟩
    let I := Ideal.span ({(q : A), w} : Set A)
    I ^ 2 = Ideal.span {(q : A)} ∧ ¬ I.IsPrincipal ∧ ¬ IsPrincipalIdealRing A := by
  intro K A w I
  have cop := hp.coprime_iff_not_dvd.mpr hc
  have sf := (Nat.squarefree_mul cop.symm).mpr ⟨hs, hp.squarefree⟩
  have D3 : 3 < d * q := by
    have : 3 ≤ q := by omega
    nlinarith
  have wm : w * w = -(d : A) * q := by
    apply Subtype.ext; change (ω : K) * ω = -((d : K)) * (q : K)
    ext <;> simp [K, omega_mul_omega_eq_mk]
  have sqI := pairSquare d q cop w wm
  have obs (z : K) (h : z ^ 2 = (q : K) ∨ -(z ^ 2) = (q : K)) : False := by
    have A1 : z.re * z.im = 0 := by
      rcases h with h | h <;> have E := congrArg QuadraticAlgebra.im h <;>
        simp [K, sq, im_mul] at E <;> linarith
    have A2 : z.re ^ 2 - (d : ℚ) * q * z.im ^ 2 = (q : ℚ) ∨
        -(z.re ^ 2 - (d : ℚ) * q * z.im ^ 2) = (q : ℚ) := by
      rcases h with h | h <;> have E := congrArg QuadraticAlgebra.re h <;>
        simp only [K, sq, re_mul, re_neg, re_natCast, Nat.cast_mul] at E <;> first
         | left; nlinarith only [E] | right; nlinarith only [E]
    have qp : 0 < (q : ℚ) := by exact_mod_cast hp.pos
    have dn : 0 < (d : ℚ) := by exact_mod_cast (by omega : 0 < d)
    rcases mul_eq_zero.mp A1 with hz | hz
    · rw [hz] at A2; rcases A2 with H | H
      · nlinarith [mul_nonneg (mul_nonneg dn.le qp.le) (sq_nonneg z.im)]
      · have E : z.im ^ 2 * (d : ℚ) = 1 := by
          apply (mul_left_cancel₀ qp.ne'); linear_combination H
        have := Rat.sq_mul_squarefree_unique (d₁ := 1) squarefree_one
          (Int.squarefree_natCast.mpr hs) 1 z.im one_ne_zero (by simpa using E.symm); omega
    · rw [hz] at A2; rcases A2 with H | H
      · have := Rat.sq_mul_squarefree_unique (d₁ := 1) squarefree_one
          (Int.squarefree_natCast.mpr hp.squarefree) z.re 1
           (by intro e; rw [e] at H; nlinarith) (by push_cast; nlinarith); omega
      · nlinarith [sq_nonneg z.re]
  have notp : ¬ I.IsPrincipal := by
    rintro ⟨z, hz⟩
    change I = Ideal.span {z} at hz
    let : Fact (∀ r : ℚ, r ^ 2 ≠ -((d * q : ℕ) : ℚ) + 0 * r) := ⟨fun r e ↦ by
      push_cast at e
      nlinarith [sq_nonneg r, show (0 : ℚ) < d * q by exact_mod_cast (by omega : 0 < d * q)]⟩
    have assoc : Associated (z * z) (q : A) := Ideal.span_singleton_eq_span_singleton.mp (by
      rw [← Ideal.span_singleton_mul_span_singleton, ← hz, ← sq]; exact sqI)
    obtain ⟨u, hu⟩ := assoc
    have E := congrArg Subtype.val hu; change (z : K) * (z : K) * (u.val : K) = (q : K) at E
    rcases signs D3 sf u with H | H
    · rw [H, mul_one] at E; exact obs z (Or.inl (by simpa [sq] using E))
    · rw [H, mul_neg_one] at E; exact obs z (Or.inr (by simpa [sq] using E))
  exact ⟨sqI, notp, fun _ ↦ notp (IsPrincipalIdealRing.principal I)⟩

end MathlibExt.NumberTheory
