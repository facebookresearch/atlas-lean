/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.SylvesterPerfectPowers
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.Recurrences.SylvesterModuloFour
public import MathlibExt.NumberTheory.Recurrences.SylvesterSequenceAlternatingDivisibility
public import MathlibExt.NumberTheory.Recurrences.SylvesterSequence
public import MathlibExt.NumberTheory.Recurrences.SylvesterSequenceMersenneSylvesterValuesEq
public import MathlibExt.NumberTheory.Recurrences.SylvesterSequenceModTen
public import MathlibExt.NumberTheory.Recurrences.SylvesterSequenceSylvesterNotPerfect
import MathlibExt.Algebra.QuadraticAlgebra.SmallDiscriminant
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sylvester numbers next to perfect powers

For `sylvester_ne_pow_add_or_sub_one`, the harder case is a power one above
a Sylvester number. Factor it in the quadratic ring of discriminant −7.
Reduction at the two roots modulo each of 43 and 67 restricts the exponent,
and lifting modulo powers of 43 rules out the remaining possibility.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted

section Helpers

open QuadraticAlgebra

private abbrev E := QuadraticAlgebra ℤ (-2) (-1)

-- Evaluation at a root of X² + X + 2 respects multiplication modulo q.
private lemma eval_pow (g : E) (q r : ℤ) (hr : r ^ 2 + r + 2 ≡ 0 [ZMOD q]) (p : ℕ) :
    (g.re + r * g.im) ^ p ≡ (g ^ p).re + r * (g ^ p).im [ZMOD q] := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, pow_succ, re_mul, im_mul]
    apply (ih.mul_right _).trans
    rw [Int.modEq_iff_dvd]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hr
    exact ⟨k * (g ^ p).im * g.im, by rw [← mul_assoc, ← mul_assoc, ← hk]; ring⟩

private lemma reduce_exp (q : ℕ) (hq : 0 < q) (z : ℤ)
    (hf : ∀ i : Fin q, (i.val : ℤ) ^ q ≡ i.val [ZMOD (q : ℤ)])
    (d k : ℕ) (hd : q = d + 1) (j : ℕ) :
    z ^ (d * k + j + 1) ≡ (z % q) ^ (j + 1) [ZMOD (q : ℤ)] := by
  have h : z ^ q ≡ z [ZMOD (q : ℤ)] := by
    have hz := Int.mod_modEq z (q : ℤ)
    have hlt := Int.emod_lt_of_pos z (show (0 : ℤ) < q by omega)
    have hi := hf ⟨(z % q).toNat, by omega⟩
    simp only [Int.toNat_of_nonneg (Int.emod_nonneg z (by omega : (q : ℤ) ≠ 0))] at hi
    exact (hz.symm.pow q).trans (hi.trans hz)
  induction k with
  | zero => simpa using (Int.mod_modEq z (q : ℤ)).symm.pow (j + 1)
  | succ k ih =>
    rw [Nat.mul_succ, show d * k + d + j + 1 = q + (d * k + j) by omega, pow_add]
    apply (h.mul_right _).trans
    rw [← pow_succ']
    exact ih

private lemma test_root (g : E) (x : ℤ) (p : ℕ) (hg : g ^ p = ⟨x, 1⟩)
    (q d : ℕ) (hq : 0 < q) (hd : q = d + 1)
    (hf : ∀ i : Fin q, (i.val : ℤ) ^ q ≡ i.val [ZMOD (q : ℤ)])
    (r : ℤ) (hr : r ^ 2 + r + 2 ≡ 0 [ZMOD (q : ℤ)]) (hp : 0 < p) :
    ((g.re % q + r * g.im) % q) ^ ((p - 1) % d + 1) % q = (x % q + r) % q := by
  have h := eval_pow g q r hr p
  rw [hg] at h
  change (g.re + r * g.im) ^ p ≡ x + r * 1 [ZMOD (q : ℤ)] at h
  rw [mul_one] at h
  have hred := reduce_exp q hq (g.re % q + r * g.im) hf d ((p - 1) / d) hd ((p - 1) % d)
  rw [Nat.div_add_mod, Nat.sub_add_cancel hp] at hred
  exact hred.symm.trans ((((Int.mod_modEq g.re (q : ℤ)).add_right _).pow p).trans
    (h.trans ((Int.mod_modEq x (q : ℤ)).symm.add_right r)))

-- At 43 the roots are 18 and 24. Write j for the residue of the exponent minus one.
private lemma table43 (t j : Fin 43) (s x : ℤ) (hs : s = 1 ∨ s = -1)
    (hx : x = 0 ∨ x = 1) (hj : j.val < 42) (he : j.val % 2 = 0)
    (h : ((t.val + 18 * s) % 43) ^ (j.val + 1) % 43 = (x + 18) % 43)
    (h' : ((t.val + 24 * s) % 43) ^ (j.val + 1) % 43 = (x + 24) % 43) :
    s = -1 ∧ (j.val = 12 ∨ j.val = 16) ∨ s = 1 ∧ j.val = 0 ∧ (t.val = 0 ∨ t.val = 1) := by
  rcases hs with rfl | rfl <;> rcases hx with rfl | rfl <;>
    revert t j <;> decide +kernel

-- At 67 the roots are 11 and 55. The negative sign would force 3 to divide the exponent.
private lemma table67 (t j : Fin 67) (x : ℤ) (hx : x = 7 ∨ x = 43 ∨ x = 65)
    (hj : j.val < 66) (he : j.val % 2 = 0) (h3 : j.val % 3 ≠ 2)
    (h : (((t.val : ℤ) + 11 * -1) % 67) ^ (j.val + 1) % 67 = (x + 11) % 67)
    (h' : (((t.val : ℤ) + 55 * -1) % 67) ^ (j.val + 1) % 67 = (x + 55) % 67) :
    False := by
  rcases hx with rfl | rfl | rfl <;> revert t j <;> decide +kernel

private lemma exponent (g : E) (x : ℤ) (p : ℕ) (hg : g ^ p = ⟨x, 1⟩)
    (hs : g.im = 1 ∨ g.im = -1) (hp : Odd p)
    (hx : x % 43 = 0 ∨ x % 43 = 1) (hy : x % 67 = 7 ∨ x % 67 = 43 ∨ x % 67 = 65) :
    g.im = 1 ∧ (p - 1) % 42 = 0 ∧ (g.re % 43 = 0 ∨ g.re % 43 = 1) := by
  obtain ⟨k, hk⟩ := hp
  have h43 := test_root g x p hg 43 42 (by decide) rfl (by decide +kernel)
  have h67 := test_root g x p hg 67 66 (by decide) rfl (by decide +kernel)
  let t : Fin 43 := ⟨(g.re % 43).toNat, by omega⟩
  let j : Fin 43 := ⟨(p - 1) % 42, by omega⟩
  have ht : (t.val : ℤ) = g.re % 43 := by dsimp [t]; omega
  have h := table43 t j g.im (x % 43) hs hx (by dsimp [j]; omega) (by dsimp [j]; omega)
    (by rw [ht]; exact h43 18 (by decide) (by omega))
    (by rw [ht]; exact h43 24 (by decide) (by omega))
  dsimp [t, j] at h
  rcases h with ⟨hs', hj⟩ | h
  · let u : Fin 67 := ⟨(g.re % 67).toNat, by omega⟩
    let i : Fin 67 := ⟨(p - 1) % 66, by omega⟩
    have hu : (u.val : ℤ) = g.re % 67 := by dsimp [u]; omega
    rw [hs'] at h67
    exact (table67 u i (x % 67) hy (by dsimp [i]; omega) (by dsimp [i]; omega)
      (by dsimp [i]; omega) (by rw [hu]; exact h67 11 (by decide) (by omega))
      (by rw [hu]; exact h67 55 (by decide) (by omega))).elim
  · omega

private lemma expansion (x : E) (n : ℕ) :
    ∃ w : E, (1 + x) ^ n = 1 + n * x + (n.choose 2 : E) * x ^ 2 + x ^ 3 * w := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + n.choose 2 + x * w, ?_⟩
    rw [pow_succ, hw, Nat.choose, Nat.choose_one_right]
    push_cast
    ring

private lemma im_scale (x : ℤ) (d : E) : ((x : E) * d).im = x * d.im := by
  simp [im_mul]

-- Raising to the 43rd power adds one factor of 43 to the increment and preserves
-- its leading coefficient modulo 43. Iterating strips all factors of 43 from k.
private lemma lift (b d : E) (hd : ¬ (43 : ℤ) ∣ (b * d).im) (l : ℤ) (hl : l ≠ 0)
    (k : ℕ) (hk : 0 < k) :
    (b * (1 + 43 * (l : E) * d) ^ k).im ≠ b.im := by
  induction k using Nat.strong_induction_on generalizing d l with
  | ind k ih =>
    by_cases h : 43 ∣ k
    · obtain ⟨m, rfl⟩ := h
      obtain ⟨w, hw⟩ := expansion (43 * (l : E) * d) 43
      let D := d + 43 * (21 * (l : E) * d ^ 2 + (l : E) ^ 2 * d ^ 3 * w)
      have he : (1 + 43 * (l : E) * d) ^ 43 = 1 + 43 * ((43 * l : ℤ) : E) * D := by
        rw [hw, show Nat.choose 43 2 = 903 by decide]
        dsimp [D]
        push_cast
        ring
      rw [pow_mul, he]
      -- The next step has an extra factor of 43.
      apply ih m (by omega) D _ (43 * l) (by omega) (by omega)
      have hD : b * D = b * d + ((43 : ℤ) : E) *
          (b * (21 * (l : E) * d ^ 2 + (l : E) ^ 2 * d ^ 3 * w)) := by
        dsimp [D]; push_cast; ring
      rw [hD, im_add, im_scale]; omega
    · obtain ⟨w, hw⟩ := expansion (43 * (l : E) * d) k
      let v := b * ((k.choose 2 : E) * (l : E) * d ^ 2 + 43 * (l : E) ^ 2 * d ^ 3 * w)
      have he : b * (1 + 43 * (l : E) * d) ^ k =
          b + ((43 * l : ℤ) : E) * (((k : ℤ) : E) * (b * d) + ((43 : ℤ) : E) * v) := by
        rw [hw]
        dsimp [v]
        push_cast
        ring
      rw [he, im_add, im_scale, im_add, im_scale, im_scale]
      intro heq
      have hz :=
        (mul_eq_zero.mp (add_left_cancel (heq.trans (add_zero _).symm))).resolve_left (by omega)
      have hdvd : (43 : ℤ) ∣ k * (b * d).im := ⟨-v.im, by omega⟩
      have hp : Prime (43 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 43)
      exact hd ((hp.dvd_mul.mp hdvd).resolve_left (by omega))

-- The imaginary coefficient of g^43 modulo 43² depends only on g modulo 43.
private lemma initial_lift (g : E) (hi : g.im = 1)
    (hr : g.re % 43 = 0 ∨ g.re % 43 = 1) :
    ∃ d : E, g ^ 42 = 1 + 43 * d ∧ ¬ (43 : ℤ) ∣ (g * d).im := by
  let b : E := ⟨g.re % 43, 1⟩
  have hb : (43 : E) ∣ b ^ 42 - 1 ∧ (b ^ 43).im = 2209943 := by
    dsimp [b]
    rcases hr with h | h <;> rw [h]
    · exact ⟨⟨⟨32739, -18655⟩, by decide +kernel⟩, by decide +kernel⟩
    · exact ⟨⟨⟨51394, 18655⟩, by decide +kernel⟩, by decide +kernel⟩
  let t : E := ↑(g.re / 43)
  have ht : g = b + 43 * t := by
    change g = b + ((43 : ℤ) : E) * t
    ext <;> simp [b, t, re_mul, im_mul] <;> omega
  have hd : (43 : E) ∣ g ^ 42 - 1 := by
    have h : (43 : E) ∣ g - b := ⟨t, by rw [ht]; ring⟩
    have h' := h.trans (sub_dvd_pow_sub_pow g b 42)
    simpa using dvd_add h' hb.1
  obtain ⟨d, hd⟩ := hd
  have he := sub_eq_iff_eq_add'.mp hd
  refine ⟨d, he, ?_⟩
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq (by decide : Nat.Prime 43) b (43 * t)
  have hpow : g ^ 43 = b ^ 43 + ((1849 : ℤ) : E) * (t ^ 2 * (43 * t) ^ 41 + b * t * u) := by
    rw [ht, hu]
    push_cast
    ring
  have hstep : g ^ 43 = g + ((43 : ℤ) : E) * (g * d) := by
    rw [pow_succ, he]
    push_cast
    ring
  have h := congrArg QuadraticAlgebra.im (hpow.symm.trans hstep)
  simp only [im_add, im_scale, hb.2, hi] at h
  omega

private lemma unit_pow (u : Eˣ) (m : ℕ) (hm : Odd m) : (u : E) ^ m = u := by
  have hu := Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp u.isUnit)
  generalize (u : E) = z at hu ⊢
  have hy : z.im = 0 := by
    simp only [norm_def] at hu
    by_contra h
    have hsq : 1 ≤ z.im ^ 2 := by
      rcases lt_or_gt_of_ne h with h | h <;> nlinarith
    rcases hu with h | h <;> nlinarith [sq_nonneg (2 * z.re - z.im)]
  have hz : z ^ 2 = 1 := by
    simp only [norm_def, hy, mul_zero, add_zero, sub_zero] at hu
    ext
    · rw [sq, re_mul, hy, re_one]
      rcases hu with h | h <;> nlinarith [sq_nonneg z.re]
    · simp [sq, im_mul, hy]
  obtain ⟨k, rfl⟩ := hm
  rw [pow_succ, pow_mul, hz, one_pow, one_mul]

private lemma extract_root (x y : ℤ) (m : ℕ) (hm : Odd m) (hx : x % 7 = 1)
    (he : x ^ 2 - x + 2 = y ^ m) : ∃ g : E, g ^ m = ⟨x, 1⟩ := by
  let : EuclideanDomain E :=
    QuadraticAlgebra.SmallDiscriminant.euclideanDomain (by decide) (by decide)
  let : GCDMonoid E := EuclideanDomain.gcdMonoid E
  let z : E := ⟨x, 1⟩
  have hz : z.norm = x ^ 2 - x + 2 := by simp [z, norm_def]; ring
  have hdiff : (z - star z).norm = 7 := by simp [z, norm_def]
  have hcop : IsCoprime z.norm (z - star z).norm := by
    rw [hz, hdiff]
    have hx' : x ≡ 1 [ZMOD 7] := hx
    have hr : x ^ 2 - x + 2 ≡ 2 [ZMOD 7] := ((hx'.pow 2).sub hx').add_right 2
    change (x ^ 2 - x + 2) % 7 = 2 at hr
    exact ⟨4, -(4 * ((x ^ 2 - x + 2) / 7) + 1), by omega⟩
  have hg : IsUnit (gcd z (star z)) := by
    apply isUnit_iff_norm_isUnit.mpr
    apply hcop.isRelPrime
    · exact map_dvd QuadraticAlgebra.norm (gcd_dvd_left _ _)
    · exact map_dvd QuadraticAlgebra.norm (dvd_sub (gcd_dvd_left _ _) (gcd_dvd_right _ _))
  have hprod : z * star z = (y : E) ^ m := by
    rw [← algebraMap_norm_eq_mul_star, hz, he]; push_cast; rfl
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow hg hprod
  exact ⟨d * u, by rw [mul_pow, unit_pow u m hm]; exact hu⟩

private lemma im_dvd (g : E) (m : ℕ) : g.im ∣ (g ^ m).im := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, im_mul]
    exact dvd_add (dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)) (dvd_mul_left _ _)

private lemma no_odd_power (x y : ℤ) (m : ℕ) (hm : Odd m) (hm' : 2 ≤ m)
    (hx : x % 7 = 1) (h43 : x % 43 = 0 ∨ x % 43 = 1)
    (h67 : x % 67 = 7 ∨ x % 67 = 43 ∨ x % 67 = 65) :
    x ^ 2 - x + 2 ≠ y ^ m := by
  intro he
  obtain ⟨g, hg⟩ := extract_root x y m hm hx he
  have h := im_dvd g m
  rw [hg] at h
  have hs := Int.isUnit_iff.mp (isUnit_of_dvd_one (show g.im ∣ 1 from h))
  obtain ⟨hi, hj, hr⟩ := exponent g x m hg hs hm h43 h67
  obtain ⟨d, hd, hnd⟩ := initial_lift g hi hr
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hj
  have hmk : m = 42 * k + 1 := by omega
  have hne := lift g d hnd 1 (by decide) k (by omega)
  rw [hmk, pow_succ', pow_mul, hd] at hg
  simp only [Int.cast_one, mul_one, hg, hi, ne_eq] at hne
  exact hne trivial

private lemma step (n : ℕ) : (sylvesterNumber (n + 1) : ℤ) =
    (sylvesterNumber n : ℤ) ^ 2 - sylvesterNumber n + 1 := by
  rw [show sylvesterNumber (n + 1) = sylvesterNumber n ^ 2 - sylvesterNumber n + 1 from
    Nat.generalizedSylvester_succ 1 n, Nat.cast_add,
    Int.ofNat_sub (Nat.le_self_pow two_ne_zero _), Nat.cast_pow, Nat.cast_one]

private lemma residues (n : ℕ) (hn : 3 ≤ n) :
    ((sylvesterNumber n : ℤ) % 43 = 0 ∨ (sylvesterNumber n : ℤ) % 43 = 1) ∧
    ((sylvesterNumber n : ℤ) % 67 = 7 ∨ (sylvesterNumber n : ℤ) % 67 = 43 ∨
      (sylvesterNumber n : ℤ) % 67 = 65) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    have h (q : ℤ) : (sylvesterNumber (n + 1) : ℤ) % q =
        (((sylvesterNumber n : ℤ) % q) ^ 2 - (sylvesterNumber n : ℤ) % q + 1) % q := by
      rw [step]
      have hq := (Int.mod_modEq (sylvesterNumber n : ℤ) q).symm
      exact ((hq.pow 2).sub hq).add_right 1
    rw [h 43, h 67]
    constructor
    · rcases ih.1 with hr | hr <;> rw [hr] <;> decide
    · rcases ih.2 with hr | hr | hr <;> rw [hr] <;> decide

private lemma not_square (x y : ℤ) (hx : 3 ≤ x) (hy : 0 ≤ y) :
    x ^ 2 - x + 2 ≠ y ^ 2 := by
  intro h
  by_cases hxy : x ≤ y
  · nlinarith
  · have : y ≤ x - 1 := by omega
    nlinarith

private lemma even_power_dvd (a m k : ℕ) (hk : k ≤ m)
    (he : 2 ∣ (a : ℤ) ^ m) : (2 : ℤ) ^ k ∣ (a : ℤ) ^ m := by
  have hp : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 2)
  exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow he) k).trans (pow_dvd_pow (a : ℤ) hk)

end Helpers

/-- **Sylvester numbers next to perfect powers.** Let $(S_n)_{n \ge 0}$ be the Sylvester
sequence, $S_0 = 2$ and $S_{n+1} = S_n^2 - S_n + 1$. For every $n$ other than $1$ and $2$ there
are no natural numbers $a \ge 2$ and $m \ge 2$ with $S_n = a^m + 1$ or $S_n = a^m - 1$.

Source: Abderrahim Makki Naciri, "A Note on Sylvester's Sequence", Proposition 3(b). -/
public theorem sylvester_ne_pow_add_or_sub_one
    (n : ℕ) (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    ¬ ∃ a m : ℕ, 2 ≤ a ∧ 2 ≤ m ∧
      ((sylvesterNumber n : ℤ) = (a : ℤ) ^ m + 1 ∨
        (sylvesterNumber n : ℤ) = (a : ℤ) ^ m - 1)
    := by
  rintro ⟨a, m, ha, hm, he⟩
  rcases n with _ | n
  · have hlow : 4 ≤ a ^ m := by
      exact (show 4 ≤ a ^ 2 by nlinarith).trans (Nat.pow_le_pow_right (by omega) hm)
    rw [show sylvesterNumber 0 = 2 by rfl, ← Nat.cast_pow] at he
    omega
  have hn : 2 ≤ n := by omega
  have h36 := sylvester_modEq_seven_mod_thirty_six (n + 1) (by omega)
  rcases he with he | he
  · have h := even_power_dvd a m 2 hm (by omega)
    change (4 : ℤ) ∣ (a : ℤ) ^ m at h
    omega
  rw [step] at he
  have hp : (sylvesterNumber n : ℤ) ^ 2 - sylvesterNumber n + 2 = (a : ℤ) ^ m := by omega
  have h7 := sylvester_modEq_seven_mod_thirty_six n hn
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
  · rw [hk, ← two_mul, mul_comm, pow_mul] at hp
    exact not_square _ _ (by omega) (by positivity) hp
  by_cases h2 : n = 2
  · subst n
    rw [show sylvesterNumber 2 = 7 by rfl] at hp
    have ha44 : (a : ℤ) ^ m = 44 := by rw [← hp]; decide
    obtain ⟨k, hk⟩ := hodd
    have h := even_power_dvd a m 3 (by omega) (by omega)
    rw [ha44] at h
    exact (by decide : ¬ (2 : ℤ) ^ 3 ∣ 44) h
  have h1764 := sylvester_modEq_forty_three_mod_1764 n (by omega)
  obtain ⟨h43, h67⟩ := residues n (by omega)
  exact no_odd_power _ _ m hodd hm (by omega) h43 h67 hp

end MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted
