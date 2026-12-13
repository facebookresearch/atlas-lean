/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Divisors
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic

/-!
# Rational fibers of a four-square quadric bundle
-/

namespace FourSquareBundle
open Finset
private abbrev Z4 :=
  ℤ × ℤ × ℤ × ℤ

private abbrev sum4 {R : Type*} [CommRing R] (x : R × R × R × R) : R :=
  x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2

private def triple (a b v : ℕ) (x : Z4) : Prop :=
  ((b : ℤ) ^ 2) * sum4 x = (v : ℤ) ^ 2 * a * (b - a)

private lemma cop {a b : ℕ} (h : a.Coprime b) (l : a ≤ b) : b.Coprime (a * (b - a)) := by
  apply Nat.Coprime.mul_right h.symm
  have e : (b - a).Coprime a := (Nat.coprime_sub_self_left l).mpr h.symm
  have aeq : b - a + a = b := Nat.sub_add_cancel l
  have f : (b - a + a).Coprime (b - a) := by simpa using e.symm
  rwa [aeq] at f

private lemma whereX {a b v : ℕ} (h : a.Coprime b) (l : a ≤ b) {x : Z4}
    (e : triple a b v x) : b ∣ v := by
  have d : ((b ^ 2 : ℕ) : ℤ) ∣ ((v ^ 2 * (a * (b - a)) : ℕ) : ℤ) := by
    refine ⟨sum4 x, ?_⟩; push_cast [l]; dsimp [triple] at e; linear_combination -e
  exact
    (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      (((cop h l).pow_left 2).dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp d))

private lemma equivSum {a b : ℕ} (l : a ≤ b) (p : 0 < b) (k : ℕ) (x : Z4) :
    triple a b (k * b) x ↔ sum4 x = (k ^ 2 * (a * (b - a)) : ℕ) := by
  have bp : (b : ℤ) ^ 2 ≠ 0 := by positivity
  change (b : ℤ) ^ 2 * sum4 x = _ ↔ _
  rw [show
      (((k * b : ℕ) : ℤ) ^ 2 * a * ((b : ℤ) - a)) =
        (b : ℤ) ^ 2 * ((k ^ 2 * (a * (b - a)) : ℕ) : ℤ)
      by
  push_cast [l]; ring]
  exact mul_right_inj' bp

private lemma rep (n : ℕ) : ∃ x : Z4, sum4 x = n := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares n; refine ⟨⟨a, b, c, d⟩, ?_⟩
  change (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = n; exact_mod_cast e

private lemma occurs {a b v : ℕ} (h : a.Coprime b) (l : a ≤ b) (p : 0 < b) :
    (∃ x, triple a b v x) ↔ b ∣ v := by
  constructor
  · rintro ⟨x, e⟩; exact whereX h l e
  · rintro ⟨k, rfl⟩; rw [mul_comm b k]; obtain ⟨x, e⟩ := rep (k ^ 2 * (a * (b - a)))
    exact ⟨x, (equivSum l p k x).mpr e⟩

private lemma primitive {a b d : ℕ} {x : Z4} (h : a.Coprime b) (l : a ≤ b) (p : 0 < b)
    (e : triple a b b x) (db : d ∣ b)
    (v : (d : ℤ) ∣ x.1 ∧ (d : ℤ) ∣ x.2.1 ∧ (d : ℤ) ∣ x.2.2.1 ∧ (d : ℤ) ∣ x.2.2.2) :
    d = 1 := by
  have z : sum4 x = ((a * (b - a) : ℕ) : ℤ) := by
    simpa using (equivSum l p 1 x).mp (by simpa using e)
  have dv : (d : ℤ) ∣ sum4 x :=
    dvd_add
      (dvd_add
        (dvd_add (dvd_pow v.1 (by decide : 2 ≠ 0)) (dvd_pow v.2.1 (by decide : 2 ≠ 0)))
        (dvd_pow v.2.2.1 (by decide : 2 ≠ 0)))
      (dvd_pow v.2.2.2 (by decide : 2 ≠ 0))
  rw [z] at dv; have one := Nat.dvd_gcd db (Int.natCast_dvd_natCast.mp dv)
  rw [(cop h l).gcd_eq_one] at one; exact Nat.eq_one_of_dvd_one one

private noncomputable def sumCount (n : ℕ) : ℕ :=
  Nat.card { x : Z4 // sum4 x = n }

private lemma card {a b : ℕ} (l : a ≤ b) (p : 0 < b) (k : ℕ) :
    Nat.card { x : Z4 // triple a b (k * b) x } = sumCount (k ^ 2 * (a * (b - a))) :=
  Nat.card_congr (Equiv.subtypeEquivRight (equivSum l p k))

private lemma rsq (q : ℚ) (h : 0 ≤ q) : ∃ x : ℚ × ℚ × ℚ × ℚ, sum4 x = q := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (q.num.natAbs * q.den)
  have den : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  refine ⟨⟨a / q.den, b / q.den, c / q.den, d / q.den⟩, ?_⟩
  change
    (a / (q.den : ℚ)) ^ 2 + (b / (q.den : ℚ)) ^ 2 + (c / (q.den : ℚ)) ^ 2 +
        (d / (q.den : ℚ)) ^ 2 =
      q
  have z : (a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (q.num : ℚ) * q.den := by
    have a0 : 0 ≤ q.num := Rat.num_nonneg.mpr h
    have eq := Int.natAbs_of_nonneg a0
    calc
      _ = (q.num.natAbs : ℚ) * q.den := by exact_mod_cast e
      _ = _ := by
        have u := congrArg (fun n : ℤ => (n : ℚ)) eq
        simp only [Int.cast_natCast] at u; rw [u]
  conv_rhs => rw [← Rat.num_div_den q]
  field_simp; linear_combination z

private lemma realFiber (t : ℚ) :
    (∃ x : ℚ × ℚ × ℚ × ℚ, t * (t - 1) + sum4 x = 0) ↔ 0 ≤ t ∧ t ≤ 1 := by
  constructor
  · rintro ⟨x, e⟩; have p : 0 ≤ sum4 x := by dsimp [sum4]; positivity
    constructor <;> by_contra! f <;> nlinarith [sq_nonneg t, sq_nonneg (t - 1)]
  · rintro ⟨l, h⟩; obtain ⟨x, e⟩ := rsq (t * (1 - t)) (mul_nonneg l (sub_nonneg.mpr h))
    exact ⟨x, by rw [e]; ring⟩

private lemma zero4 (x : ℚ × ℚ × ℚ × ℚ) (e : sum4 x = 0) : x = 0 := by
  obtain ⟨a, b, c, d⟩ := x; change a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 at e
  ext <;> dsimp <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

private def jac (n : ℕ) : ℕ :=
  8 * ∑ d ∈ n.divisors.filter (fun d => ¬4 ∣ d), d

/-- **Least integral coordinates on a quadric bundle.**
At $t=a/b$ in lowest terms with $b>0$, the finite fiber is defined by
$t(t-1)x_0^2+x_1^2+x_2^2+x_3^2+x_4^2=0$. It has rational points
exactly when $0\le t\le1$. At either endpoint only the projective vertex
remains. The quadric at infinity has equation $X_0^2+\sum_{i=1}^4 x_i^2=0$
and has no rational point.

For $0<a<b$, the positive integral first coordinates are precisely $kb$,
$k\ge1$. At $x_0=kb$ the other four coordinates have squared lengths
summing to $n=k^2a(b-a)$. Assuming Jacobi’s formula for ordered signed
four-square representations, the count is $8\sum_{d\mid n,\,4\nmid d}d$.
Every vector with first coordinate $b$ is primitive. Thus at $t=35/72$
the least positive first coordinate is $72$, attained by $14592$ vectors.

Source: B. Poonen, [Rational Points on Varieties](https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=263),
§8.6.2, pp. 249–250. The quadric family is used before base change to a
curve. The denominator and representation counts are derived here. -/
public theorem least_projective_denominators_in_the_four_square_quadric_bundle :
    let S {R : Type} [CommRing R] (x : R × R × R × R) :=
      x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2
    let H (a b v : ℕ) (x : ℤ × ℤ × ℤ × ℤ) :=
      (b : ℤ) ^ 2 * S x = (v : ℤ) ^ 2 * a * (b - a)
    let J (n : ℕ) := 8 * ∑ d ∈ n.divisors.filter (fun d => ¬4 ∣ d), d
    (∀ t : ℚ, (∃ x : ℚ × ℚ × ℚ × ℚ, t * (t - 1) + S x = 0) ↔ 0 ≤ t ∧ t ≤ 1) ∧
      (∀ (v : ℚ) (x : ℚ × ℚ × ℚ × ℚ), v ^ 2 + S x = 0 → v = 0 ∧ x = 0) ∧
        (∀ x : ℚ × ℚ × ℚ × ℚ, S x = 0 → x = 0) ∧
          (∀ a b : ℕ,
              a.Coprime b →
                0 < a →
                  a < b →
                    (∀ v : ℕ, (∃ x, H a b v x) ↔ b ∣ v) ∧
                      IsLeast {v : ℕ | 0 < v ∧ ∃ x, H a b v x} b ∧
                        (∀ (x : ℤ × ℤ × ℤ × ℤ) (d : ℕ),
                          H a b b x →
                            d ∣ b →
                              (d : ℤ) ∣ x.1 →
                                (d : ℤ) ∣ x.2.1 →
                                  (d : ℤ) ∣ x.2.2.1 → (d : ℤ) ∣ x.2.2.2 → d = 1)) ∧
            ((∀ n : ℕ, 0 < n → Nat.card { x : ℤ × ℤ × ℤ × ℤ // S x = (n : ℤ) } = J n) →
              (∀ a b k : ℕ,
                  0 < a →
                    a < b →
                      0 < k →
                        Nat.card { x : ℤ × ℤ × ℤ × ℤ // H a b (k * b) x } =
                          J (k ^ 2 * (a * (b - a)))) ∧
                Nat.card { x : ℤ × ℤ × ℤ × ℤ // H 35 72 72 x } = 14592) := by
  intro _ _ _; refine ⟨realFiber, ?_, zero4, ?_, ?_⟩
  · intro v x e; have h : 0 ≤ sum4 x := by dsimp [sum4]; positivity
    change v ^ 2 + sum4 x = 0 at e; have zv : v = 0 := by nlinarith
    exact ⟨zv, zero4 _ (by nlinarith)⟩
  · intro a b h ha l; have pb := ha.trans l; have f := fun v => @occurs a b v h l.le pb
    refine
      ⟨f, ⟨⟨pb, (f b).mpr dvd_rfl⟩, fun v ⟨pv, hv⟩ => Nat.le_of_dvd pv ((f v).mp hv)⟩,
        ?_⟩
    intro x d e u i j k m; exact primitive h l.le pb e u ⟨i, j, k, m⟩
  · intro J
    have f (a b k : ℕ) (ha : 0 < a) (hb : a < b) (hk : 0 < k) :
      Nat.card { x : Z4 // triple a b (k * b) x } = jac (k ^ 2 * (a * (b - a))) := by
      rw [card hb.le (ha.trans hb) k]
      exact J _ (mul_pos (pow_pos hk _) (mul_pos ha (Nat.sub_pos_of_lt hb)))
    refine ⟨f, ?_⟩
    exact (f 35 72 1 (by decide) (by decide) (by decide)).trans (by decide +kernel)


end FourSquareBundle
