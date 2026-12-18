/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Squarefree
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.EllipticCurveTwoPQRank
public import MathlibExt.NumberTheory.Padics.MultivariableHensel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank bounds for curves `y² = x³ - 2pqx`

Let `r` be a positive integer such that `p = 272r² + 120r + 9` and `q = 2p + 9` are prime. We
prove `MetaMathlibExt.finrank_point_two_mul_mul_eq_three`: if the rank of the rational point group
of `E : y² = x³ - 2pqx` is odd, then it equals three.

The proof bounds the index of `2E(ℚ)` from both sides. The square class of the `x`-coordinate
gives a homomorphism `α` to `ℚˣ / (ℚˣ)²` whose image has at most eight elements. On its kernel,
the square classes of the companion curve `y² = x³ + 8pqx`, taken modulo `2pq`, give a second
homomorphism with at most two values and kernel `2E(ℚ)`. So the index is at most `16`. The points
`(q, 3q)`, `(-2p, 6p)`, `(0, 0)` and a point with `x`-coordinate `((68r + 15) / 2)²` show that the
index is at least `8`. The `2`-primary torsion of `E(ℚ)` is `{O, (0, 0)}`, so the index is
`2 ^ (rank + 1)`.

For arbitrary distinct odd primes the same two descent steps have at most sixteen and four
values, respectively. This gives rank at most five, independently of the Legendre symbol, and
proves `MetaMathlibExt.finrank_point_two_mul_mul_eq_one_or_three_or_five` under oddness.
-/

namespace MetaMathlibExt.finrank_point_two_mul_mul_eq_three

private def OnCurve (B x y : ℚ) : Prop := y ^ 2 = x * (x ^ 2 + B)

private lemma val_add {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : padicValRat p x < padicValRat p y) :
    x + y ≠ 0 ∧ padicValRat p (x + y) = padicValRat p x := by
  have hne : x + y ≠ 0 := by
    intro he
    have hy' : y = -x := by linarith
    simp [hy'] at h
  exact ⟨hne, padicValRat.add_eq_of_lt hne hx hy h⟩

private lemma even_val_away {l : ℕ} [Fact l.Prime] {B : ℤ} {x y : ℚ}
    (hB : ¬(l : ℤ) ∣ B) (hx : x ≠ 0) (hxy : OnCurve B x y) :
    Even (padicValRat l x) := by
  have hB0 : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h ↦ hB (h ▸ dvd_zero _))
  have hvB : padicValRat l (B : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hB]
    simp
  have hvx : padicValRat l (x ^ 2) = 2 * padicValRat l x := by
    rw [padicValRat.pow]
    norm_num
  have he := congrArg (padicValRat l) hxy
  change padicValRat l (y ^ 2) = padicValRat l (x * (x ^ 2 + B)) at he
  rcases lt_trichotomy (padicValRat l x) 0 with hn | hz | hp
  · obtain ⟨hne, hval⟩ :=
      val_add (pow_ne_zero 2 hx) hB0 (by rw [hvx, hvB]; omega)
    rw [padicValRat.pow, padicValRat.mul hx hne, hval, hvx] at he
    exact ⟨padicValRat l y - padicValRat l x, by omega⟩
  · simp [hz]
  · obtain ⟨hne, hval⟩ := val_add hB0 (pow_ne_zero 2 hx) (by rw [hvx, hvB]; omega)
    rw [add_comm] at hne hval
    rw [padicValRat.pow, padicValRat.mul hx hne, hval, hvB] at he
    exact ⟨padicValRat l y, by omega⟩

private lemma squarefree_part (x : ℚ) :
    ∃ (d : ℤ) (s : ℚ), Squarefree d ∧ x = (d : ℚ) * s ^ 2 := by
  let n : ℤ := x.num * x.den
  obtain ⟨b, a, hab, ha⟩ := exists_sq_mul_squarefree n.natAbs
  have hab' : (n.natAbs : ℤ) = (a : ℤ) * (b : ℤ) ^ 2 := by
    exact_mod_cast (mul_comm (b ^ 2) a ▸ hab.symm)
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hnum : (x.num : ℚ) = x * (x.den : ℚ) := (div_eq_iff hd).mp x.num_div_den
  have hrat : x = (n : ℚ) / (x.den : ℚ) ^ 2 := by
    dsimp [n]
    push_cast
    rw [hnum]
    field_simp
  rcases Int.natAbs_eq n with h | h
  · refine ⟨a, b / (x.den : ℚ), Int.squarefree_natCast.mpr ha, hrat.trans ?_⟩
    rw [h, hab']
    push_cast
    ring
  · refine ⟨-(a : ℤ), b / (x.den : ℚ), ?_, hrat.trans ?_⟩
    · simpa [← Int.squarefree_natAbs] using ha
    · rw [h, hab']
      push_cast
      ring

private lemma val_squarefree {l : ℕ} [Fact l.Prime] {d : ℤ} (hd : Squarefree d) :
    padicValRat l (d : ℚ) = if (l : ℤ) ∣ d then 1 else 0 := by
  rw [padicValRat.of_int]
  split_ifs with hl
  · have h1 : 1 ≤ padicValInt l d := by
      simpa [hd.ne_zero] using (padicValInt_dvd_iff (p := l) 1 d).mp (by simpa using hl)
    have h2 : ¬2 ≤ padicValInt l d := by
      intro hh
      have hs := (padicValInt_dvd_iff (p := l) 2 d).mpr (.inr hh)
      exact (Int.squarefree_iff_prime_sq_not_dvd.mp hd l Fact.out) hs
    omega
  · simp [padicValInt.eq_zero_of_not_dvd hl]

private lemma part_dvd {B d : ℤ} {x y s : ℚ} (hx : x ≠ 0)
    (hxy : OnCurve B x y) (hd : Squarefree d) (hxs : x = (d : ℚ) * s ^ 2) : d ∣ B := by
  rw [← Int.natAbs_dvd_natAbs]
  by_cases hB : B = 0
  · simp [hB]
  apply (Nat.factorization_le_iff_dvd (by simpa using hd.ne_zero) (by simpa using hB)).mp
  intro l
  by_cases hl : l.Prime
  · let : Fact l.Prime := ⟨hl⟩
    have hd' := Int.squarefree_natAbs.mpr hd
    by_cases hld : l ∣ d.natAbs
    · rw [Nat.factorization_eq_one_of_squarefree hd' hl hld]
      have hld' : (l : ℤ) ∣ d := Int.natCast_dvd.mpr hld
      have hlB : (l : ℤ) ∣ B := by
        by_contra hn
        obtain ⟨z, hz⟩ := even_val_away hn hx hxy
        have hs : s ≠ 0 := by rintro rfl; exact hx (by simpa using hxs)
        rw [hxs, padicValRat.mul (Int.cast_ne_zero.mpr hd.ne_zero) (pow_ne_zero 2 hs),
          padicValRat.pow, val_squarefree hd, ite_eq_left hld'] at hz
        omega
      exact (hl.dvd_iff_one_le_factorization (by simpa using hB)).mp (Int.natCast_dvd.mp hlB)
    · simp [Nat.factorization_eq_zero_of_not_dvd hld]
  · simp [Nat.factorization_eq_zero_of_not_prime d.natAbs hl]

private lemma invert_x {B x y : ℚ} (hx : x ≠ 0) (hxy : OnCurve B x y) :
    OnCurve B (B / x) (B * y / x ^ 2) := by
  unfold OnCurve at *
  field_simp
  linear_combination B ^ 2 * hxy

private lemma quartic {B d e : ℤ} {x y s : ℚ} (hx : x ≠ 0)
    (hxy : OnCurve B x y) (hxs : x = (d : ℚ) * s ^ 2) (hB : B = d * e) :
    ∃ u v w : ℤ, u.natAbs.Coprime v.natAbs ∧ w ^ 2 = d * u ^ 4 + e * v ^ 4 := by
  have hd : (d : ℚ) ≠ 0 := left_ne_zero_of_mul (hxs ▸ hx)
  have hs : s ≠ 0 := by rintro rfl; exact hx (by simpa using hxs)
  have hv : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_ne_zero
  have hu : (s.num : ℚ) = s * (s.den : ℚ) := (div_eq_iff hv).mp s.num_div_den
  have hsq : IsSquare ((↑(d * s.num ^ 4 + e * (s.den : ℤ) ^ 4) : ℚ)) := by
    refine ⟨y * (s.den : ℚ) ^ 2 / ((d : ℚ) * s), ?_⟩
    push_cast
    rw [hu]
    unfold OnCurve at hxy
    rw [hxs, hB] at hxy
    push_cast at hxy
    field_simp
    linear_combination -hxy
  obtain ⟨w, hw⟩ := Rat.isSquare_intCast_iff.mp hsq
  exact ⟨s.num, s.den, w, by simpa using s.reduced, by simpa [pow_two] using hw.symm⟩


-- Inversion by the coefficient interchanges the two parities of the 2-adic valuation.
private lemma odd_part {B : ℤ} {x y : ℚ} (hB : B ≠ 0)
    (hpar : Odd (padicValRat 2 (B : ℚ))) (hx : x ≠ 0) (hxy : OnCurve B x y) :
    ∃ (d : ℤ) (s t : ℚ), Squarefree d ∧ ¬(2 : ℤ) ∣ d ∧ d ∣ B ∧
      OnCurve B ((d : ℚ) * s ^ 2) t ∧
      (x = (d : ℚ) * s ^ 2 ∨ (B : ℚ) / x = (d : ℚ) * s ^ 2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hb : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have oddpart {X Y : ℚ} (hX : X ≠ 0) (h : Even (padicValRat 2 X))
      (hXY : OnCurve B X Y) :
      ∃ (d : ℤ) (s : ℚ), Squarefree d ∧ ¬(2 : ℤ) ∣ d ∧ d ∣ B ∧
        X = (d : ℚ) * s ^ 2 := by
    obtain ⟨d, s, hd, hds⟩ := squarefree_part X
    have hs : s ≠ 0 := by rintro rfl; exact hX (by simpa using hds)
    refine ⟨d, s, hd, ?_, part_dvd hX hXY hd hds, hds⟩
    intro h2
    obtain ⟨i, hi⟩ := h
    rw [hds, padicValRat.mul (Int.cast_ne_zero.mpr hd.ne_zero) (pow_ne_zero 2 hs),
      padicValRat.pow, val_squarefree hd, ite_eq_left (show ((2 : ℕ) : ℤ) ∣ d from h2)] at hi
    omega
  by_cases h : Even (padicValRat 2 x)
  · obtain ⟨d, s, hd, h2, hdvd, hds⟩ := oddpart hx h hxy
    exact ⟨d, s, y, hd, h2, hdvd, hds ▸ hxy, .inl hds⟩
  · have hinv := invert_x hx hxy
    have h' : Even (padicValRat 2 ((B : ℚ) / x)) := by
      rw [padicValRat.div hb hx]
      obtain ⟨a, ha⟩ := hpar
      obtain ⟨b, hb⟩ := Int.not_even_iff_odd.mp h
      exact ⟨a - b, by omega⟩
    obtain ⟨d, s, hd, h2, hdvd, hds⟩ := oddpart (div_ne_zero hb hx) h' hinv
    exact ⟨d, s, _, hd, h2, hdvd, hds ▸ hinv, .inr hds⟩

private lemma odd_dvd {k : ℕ} {d : ℤ} {n : ℕ} (h2 : ¬(2 : ℤ) ∣ d)
    (h : d.natAbs ∣ 2 ^ k * n) : d ∣ (n : ℤ) := by
  have hc : d.natAbs.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr h2)).symm
  exact Int.natAbs_dvd_natAbs.mp (by simpa using (hc.pow_right k).dvd_of_dvd_mul_left h)

private def signedFactors (p q : ℕ) : List (ℤ × ℤ) :=
  [(1, (p : ℤ) * q), (-1, -((p : ℤ) * q)),
    (p, q), (-(p : ℤ), -(q : ℤ)), (q, p), (-(q : ℤ), -(p : ℤ)),
    ((p : ℤ) * q, 1), (-((p : ℤ) * q), -1)]

private lemma divisor_cases {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {d : ℤ}
    (hd : d ∣ (p : ℤ) * q) :
    ∃ e : ℤ, d * e = (p : ℤ) * q ∧
      (d, e) ∈ signedFactors p q := by
  have hn : d.natAbs ∣ p * q := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hd
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hn
  rcases Int.natAbs_eq d with hs | hs <;>
    rcases (Nat.dvd_prime hp).mp ha with ha | ha <;> subst a <;>
    rcases (Nat.dvd_prime hq).mp hb with hb | hb <;> subst b <;>
    rw [← hab] at hs <;> subst d <;> push_cast
  · exact ⟨(p : ℤ) * q, by ring, by simp [signedFactors]⟩
  · exact ⟨(p : ℤ), by ring, by simp [signedFactors]⟩
  · exact ⟨(q : ℤ), by ring, by simp [signedFactors]⟩
  · exact ⟨1, by ring, by simp [signedFactors]⟩
  · exact ⟨-((p : ℤ) * q), by ring, by simp [signedFactors]⟩
  · exact ⟨-(p : ℤ), by ring, by simp [signedFactors]⟩
  · exact ⟨-(q : ℤ), by ring, by simp [signedFactors]⟩
  · exact ⟨-1, by ring, by simp [signedFactors]⟩

private lemma odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p % 2 = 1 :=
  Nat.odd_iff.mp (hp.odd_of_ne_two hp2)

private lemma coeff_val {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) {k : ℤ} (hk : k = -2 ∨ k = 8) :
    Odd (padicValRat 2 ((k * (p : ℤ) * q : ℤ) : ℚ)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hk0 : (k : ℚ) ≠ 0 := by rcases hk with rfl | rfl <;> norm_num
  have hvalp : padicValRat 2 (p : ℚ) = 0 := by
    rw [← padicValRat_of_nat, multiplicity_primes (Ne.symm hp2)]
    rfl
  have hvalq : padicValRat 2 (q : ℚ) = 0 := by
    rw [← padicValRat_of_nat, multiplicity_primes (Ne.symm hq2)]
    rfl
  push_cast
  rw [padicValRat.mul (mul_ne_zero hk0 hp0) hq0, padicValRat.mul hk0 hp0, hvalp, hvalq]
  simp only [add_zero]
  rcases hk with rfl | rfl
  · change Odd (padicValRat 2 (-(2 : ℚ)))
    rw [padicValRat.neg, show (2 : ℚ) = ((2 : ℕ) : ℚ) by rfl,
      padicValRat.self (by decide : 1 < 2)]
    decide
  · change Odd (padicValRat 2 ((2 : ℚ) ^ 3))
    rw [padicValRat.pow, show (2 : ℚ) = ((2 : ℕ) : ℚ) by rfl,
      padicValRat.self (by decide : 1 < 2)]
    decide

-- After the inversion, the odd squarefree part divides pq and yields a primitive quartic.
private lemma normalized_point {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) {k : ℤ} (hk : k = -2 ∨ k = 8)
    {x y : ℚ} (hx : x ≠ 0) (hxy : OnCurve ((k * (p : ℤ) * q : ℤ) : ℚ) x y) :
    ∃ (d e u v w : ℤ) (s : ℚ), d * e = (p : ℤ) * q ∧
      (d, e) ∈ signedFactors p q ∧
      u.natAbs.Coprime v.natAbs ∧ w ^ 2 = d * u ^ 4 + k * e * v ^ 4 ∧
      (x = (d : ℚ) * s ^ 2 ∨ ((k * (p : ℤ) * q : ℤ) : ℚ) / x = (d : ℚ) * s ^ 2) := by
  have hB : k * (p : ℤ) * q ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (by exact_mod_cast hp.ne_zero))
      (by exact_mod_cast hq.ne_zero)
    rcases hk with rfl | rfl <;> decide
  obtain ⟨d, s, t, _, h2, hdiv, ht, hs⟩ :=
    odd_part hB (coeff_val hp hq hp2 hq2 hk) hx hxy
  have hdk : d.natAbs ∣ k.natAbs * (p * q) := by
    simpa [Int.natAbs_mul, mul_assoc] using Int.natAbs_dvd_natAbs.mpr hdiv
  have hdpq : d ∣ (p : ℤ) * q := by
    rw [← Int.natCast_mul]
    rcases hk with rfl | rfl
    · exact odd_dvd h2 (k := 1) hdk
    · exact odd_dvd h2 (k := 3) hdk
  obtain ⟨e, he, hm⟩ := divisor_cases hp hq hdpq
  have hds : (d : ℚ) * s ^ 2 ≠ 0 := by
    rcases hs with h | h
    · exact h ▸ hx
    · exact h ▸ div_ne_zero (Int.cast_ne_zero.mpr hB) hx
  obtain ⟨u, v, w, huv, hw⟩ := quartic hds ht rfl
    (show k * (p : ℤ) * q = d * (k * e) from by rw [mul_assoc, ← he]; ring)
  exact ⟨d, e, u, v, w, s, he, hm, huv, hw, hs⟩


private lemma no_common_prime {l : ℕ} (hl : l.Prime) {u v : ℤ}
    (hc : u.natAbs.Coprime v.natAbs) (hu : (l : ℤ) ∣ u) (hv : (l : ℤ) ∣ v) : False := by
  have h := Nat.dvd_gcd (Int.natCast_dvd.mp hu) (Int.natCast_dvd.mp hv)
  rw [hc.gcd_eq_one] at h
  exact hl.not_dvd_one h

private lemma fourth16 (u : ℤ) :
    (u : ZMod 16) ^ 4 = if 2 ∣ u then 0 else 1 := by
  have h : ∀ a : ZMod 16, a ^ 4 = if a.val % 2 = 0 then 0 else 1 := by decide
  have hv := ZMod.val_intCast (n := 16) u
  have hv' : ((u : ZMod 16).val % 2 = 0) ↔ (2 : ℤ) ∣ u := by
    rw [Int.dvd_iff_emod_eq_zero]
    omega
  simpa [hv'] using h (u : ZMod 16)

private lemma quartic_u_odd {d e u v w k : ℤ} (hk : k = -2 ∨ k = 8)
    (he : ¬(2 : ℤ) ∣ e) (hc : u.natAbs.Coprime v.natAbs)
    (hw : w ^ 2 = d * u ^ 4 + k * e * v ^ 4) : ¬(2 : ℤ) ∣ u := by
  intro hu
  have hv : ¬(2 : ℤ) ∣ v := no_common_prime Nat.prime_two hc hu
  have hh := congrArg (fun z : ℤ ↦ (z : ZMod 16)) hw
  push_cast at hh
  rw [fourth16, fourth16] at hh
  simp only [ite_eq_left hu, ite_eq_right hv, mul_zero, zero_add, mul_one] at hh
  have h : ∀ a w : ZMod 16, a.val % 2 = 1 →
      w ^ 2 ≠ -2 * a ∧ w ^ 2 ≠ 8 * a := by decide
  have he' : (e : ZMod 16).val % 2 = 1 := by
    rw [Int.dvd_iff_emod_eq_zero] at he
    have := ZMod.val_intCast (n := 16) e
    omega
  obtain ⟨hneg, hpos⟩ := h (e : ZMod 16) (w : ZMod 16) he'
  rcases hk with rfl | rfl
  · exact hneg (by simpa using hh)
  · exact hpos (by simpa using hh)

private lemma fourth8 (u : ℤ) :
    (u : ZMod 8) ^ 4 = if 2 ∣ u then 0 else 1 := by
  have h : ∀ a : ZMod 8, a ^ 4 = if a.val % 2 = 0 then 0 else 1 := by decide
  have hv := ZMod.val_intCast (n := 8) u
  have hv' : ((u : ZMod 8).val % 2 = 0) ↔ (2 : ℤ) ∣ u := by
    rw [Int.dvd_iff_emod_eq_zero]
    omega
  simpa [hv'] using h (u : ZMod 8)

private lemma odd_factors {d e : ℤ} {p q : ℕ} (hp : p % 2 = 1) (hq : q % 2 = 1)
    (he : d * e = (p : ℤ) * q) : ¬(2 : ℤ) ∣ d ∧ ¬(2 : ℤ) ∣ e := by
  have hprod : ¬(2 : ℤ) ∣ (p : ℤ) * q := by
    change ¬((2 : ℕ) : ℤ) ∣ (p : ℤ) * q
    rw [← Int.natCast_mul, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, hp, hq]
    decide
  rw [← he] at hprod
  exact ⟨fun h ↦ hprod (dvd_mul_of_dvd_left h _), fun h ↦ hprod (dvd_mul_of_dvd_right h _)⟩

private def admissible (d e : ℤ) : Prop :=
  (d : ZMod 8) = 1 ∨ (d : ZMod 8) - 2 * (e : ZMod 8) = 1

private instance admissibleDecidable (d e : ℤ) : Decidable (admissible d e) :=
  inferInstanceAs (Decidable (_ ∨ _))

private lemma original_admissible {d e u v w : ℤ}
    (hd : ¬(2 : ℤ) ∣ d) (he : ¬(2 : ℤ) ∣ e) (hc : u.natAbs.Coprime v.natAbs)
    (hw : w ^ 2 = d * u ^ 4 + (-2) * e * v ^ 4) : admissible d e := by
  have hu := quartic_u_odd (.inl rfl) he hc hw
  have hh := congrArg (fun z : ℤ ↦ (z : ZMod 8)) hw
  push_cast at hh
  rw [fourth8, fourth8] at hh
  have hd' : (d : ZMod 8).val % 2 = 1 := by
    rw [Int.dvd_iff_emod_eq_zero] at hd
    have := ZMod.val_intCast (n := 8) d
    omega
  have h : ∀ d : ZMod 8, d.val % 2 = 1 → ∀ e w : ZMod 8,
      (w ^ 2 = d ∨ w ^ 2 = d - 2 * e) → d = 1 ∨ d - 2 * e = 1 := by decide
  refine h (d : ZMod 8) hd' (e : ZMod 8) (w : ZMod 8) ?_
  by_cases hv : (2 : ℤ) ∣ v
  · exact .inl (by simpa [hu, hv] using hh)
  · exact .inr (by simpa [hu, hv, sub_eq_add_neg] using hh)

private lemma dual_admissible {d e u v w : ℤ}
    (hd : ¬(2 : ℤ) ∣ d) (he : ¬(2 : ℤ) ∣ e) (hc : u.natAbs.Coprime v.natAbs)
    (hw : w ^ 2 = d * u ^ 4 + 8 * e * v ^ 4) : (d : ZMod 8) = 1 := by
  have hu := quartic_u_odd (.inr rfl) he hc hw
  have hh := congrArg (fun z : ℤ ↦ (z : ZMod 8)) hw
  push_cast at hh
  rw [fourth8] at hh
  have hh' : (w : ZMod 8) ^ 2 = (d : ZMod 8) := by
    simpa [hu, show (8 : ZMod 8) = 0 by decide] using hh
  have hd' : (d : ZMod 8).val % 2 = 1 := by
    rw [Int.dvd_iff_emod_eq_zero] at hd
    have := ZMod.val_intCast (n := 8) d
    omega
  have h : ∀ w : ZMod 8, (w ^ 2).val % 2 = 1 → w ^ 2 = 1 := by decide
  exact hh' ▸ h (w : ZMod 8) (hh'.symm ▸ hd')

private def Cases (p q : ℕ) : Prop := p % 8 = 1 ∧ q % 8 = 3

private lemma cases_ne_two {p q : ℕ} (h : Cases p q) : p ≠ 2 ∧ q ≠ 2 := by
  obtain ⟨hp, hq⟩ := h
  constructor <;> intro he <;> omega

private lemma cast_mod8 {p a : ℕ} (h : p % 8 = a) : (p : ZMod 8) = (a : ZMod 8) := by
  rw [← ZMod.natCast_mod p 8, h]

private def originalReps (p q : ℕ) : List (ℤ × ℤ) :=
  (signedFactors p q).filter fun de ↦ admissible de.1 de.2

private lemma originalReps_length {p q : ℕ} (h : Cases p q) :
    (originalReps p q).length ≤ 4 := by
  obtain ⟨hp, hq⟩ := h
  simp only [originalReps, signedFactors, List.filter_cons, List.filter_nil,
    admissible, Int.cast_one, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
    cast_mod8 hp, cast_mod8 hq]
  exact of_decide_eq_true rfl

-- Only positive odd divisors congruent to one modulo eight occur on the companion curve.
private def dualReps (p q : ℕ) : List ℤ :=
  [1, (p : ℤ), (q : ℤ), (p : ℤ) * q].filter fun d ↦ (d : ZMod 8) = 1

private lemma dualReps_length {p q : ℕ} (h : Cases p q) : (dualReps p q).length ≤ 2 := by
  obtain ⟨hp, hq⟩ := h
  simp only [dualReps, List.filter_cons, List.filter_nil, Int.cast_one, Int.cast_mul,
    Int.cast_natCast, cast_mod8 hp, cast_mod8 hq]
  exact of_decide_eq_true rfl

private lemma dual_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {d e : ℤ}
    (hd : 0 < d) (hm : (d, e) ∈ signedFactors p q) (hm8 : (d : ZMod 8) = 1) :
    d ∈ dualReps p q := by
  have hpz : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have hqz : 0 < (q : ℤ) := by exact_mod_cast hq.pos
  have hpqz : 0 < (p : ℤ) * q := mul_pos hpz hqz
  simp only [signedFactors, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hm
  simp only [dualReps, List.mem_filter, decide_eq_true_eq, hm8, and_true, List.mem_cons,
    List.not_mem_nil, or_false]
  omega

private lemma dual_squares {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    {x y : ℚ} (hx : x ≠ 0) (hxy : OnCurve (8 * p * q) x y) :
    ∃ (d : ℤ) (s : ℚ), d ∈ dualReps p q ∧
      (x = (d : ℚ) * s ^ 2 ∨ (8 * p * q : ℚ) / x = (d : ℚ) * s ^ 2) := by
  have hprec : OnCurve ((8 * (p : ℤ) * q : ℤ) : ℚ) x y := by push_cast; exact hxy
  obtain ⟨d, e, u, v, w, s, he, hm, hc, hw, hds⟩ :=
    normalized_point hp hq hp2 hq2 (.inr rfl) hx hprec
  have hB : 0 < (8 * p * q : ℚ) :=
    mul_pos (mul_pos (by norm_num) (by exact_mod_cast hp.pos)) (by exact_mod_cast hq.pos)
  have hx' : 0 < x := by
    have hpos : 0 < x ^ 2 + (8 * p * q : ℚ) := add_pos_of_nonneg_of_pos (sq_nonneg x) hB
    have hy : 0 ≤ x * (x ^ 2 + (8 * p * q : ℚ)) := hxy ▸ sq_nonneg y
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hy hpos) hx.symm
  push_cast at hds
  have hd : 0 < d := by
    have hs : 0 < (d : ℚ) * s ^ 2 := by
      rcases hds with hh | hh
      · exact hh ▸ hx'
      · exact hh ▸ div_pos hB hx'
    have := pos_of_mul_pos_left hs (sq_nonneg s)
    exact_mod_cast this
  have ⟨hdodd, heodd⟩ := odd_factors (odd_prime hp hp2) (odd_prime hq hq2) he
  exact ⟨d, s, dual_pair hp hq hd hm (dual_admissible hdodd heodd hc hw), hds⟩

open WeierstrassCurve

private abbrev Curve (B : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, B, 0⟩

private lemma equation_iff {B x y : ℚ} :
    (Curve B).toAffine.Equation x y ↔ OnCurve B x y := by
  rw [Affine.equation_iff]
  simp only [zero_mul, add_zero]
  unfold OnCurve
  ring_nf

private lemma nonsingular_of_onCurve {B x y : ℚ} (hB : B ≠ 0) (h : OnCurve B x y) :
    (Curve B).toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff, equation_iff, and_iff_right h]
  change 0 * y ≠ 3 * x ^ 2 + 2 * 0 * x + B ∨ y ≠ -y - 0 * x - 0
  by_cases hy : y = 0
  · left
    unfold OnCurve at h
    rw [hy] at h
    have hh : x * (x ^ 2 + B) = 0 := by linarith
    rcases mul_eq_zero.mp hh with rfl | hh
    · simpa using Ne.symm hB
    · intro hn
      have hx : x ^ 2 = 0 := by linarith
      exact hB (by linarith)
  · right
    intro hn
    apply hy
    linarith

private def torsionPoint {B : ℚ} (hB : B ≠ 0) : (Curve B).toAffine.Point :=
  .some 0 0 (nonsingular_of_onCurve hB (by simp [OnCurve]))

private lemma torsion_add_self {B : ℚ} (hB : B ≠ 0) :
    torsionPoint hB + torsionPoint hB = 0 :=
  Affine.Point.add_self_of_Y_eq (by simp [Affine.negY])

private lemma point_of_x_zero {B : ℚ} (hB : B ≠ 0) {x y : ℚ}
    (hy : (Curve B).toAffine.Nonsingular x y) (hx : x = 0) :
    Affine.Point.some x y hy = torsionPoint hB := by
  subst x
  have hh := equation_iff.mp hy.1
  have : y = 0 := by simpa [OnCurve] using hh
  subst y
  rfl

private abbrev SquareClasses := ℚˣ ⧸ Subgroup.square ℚˣ

private noncomputable def squareClass (x : ℚ) : SquareClasses :=
  if hx : x ≠ 0 then QuotientGroup.mk (Units.mk0 x hx) else 1

private lemma squareClass_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    squareClass (x * y) = squareClass x * squareClass y := by
  simp only [squareClass, dite_eq_left hx, dite_eq_left hy, dite_eq_left (mul_ne_zero hx hy)]
  rw [← QuotientGroup.mk_mul]
  congr 1
  ext
  rfl

private lemma squareClasses_mul_self (c : SquareClasses) : c * c = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, Subgroup.mem_square]
  exact ⟨u, rfl⟩

private lemma squareClass_eq_one {x : ℚ} (hx : x ≠ 0) :
    squareClass x = 1 ↔ IsSquare x := by
  simp only [squareClass, dite_eq_left hx, QuotientGroup.eq_one_iff, Subgroup.mem_square]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, congrArg Units.val hu⟩
  · rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := left_ne_zero_of_mul (hu ▸ hx)
    exact ⟨Units.mk0 u hu0, Units.ext hu⟩

private lemma squareClass_div {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    squareClass (x / y) = squareClass x * squareClass y := by
  have he := squareClass_mul (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at he
  rw [he, mul_assoc, squareClasses_mul_self, mul_one]

private lemma squareClass_mul_sq {x s : ℚ} (hx : x ≠ 0) (hs : s ≠ 0) :
    squareClass (x * s ^ 2) = squareClass x := by
  rw [squareClass_mul hx (pow_ne_zero 2 hs),
    (squareClass_eq_one (pow_ne_zero 2 hs)).mpr (IsSquare.sq _), mul_one]

private noncomputable def pointClass {B : ℚ} : (Curve B).toAffine.Point → SquareClasses
  | .zero => 1
  | .some x _ _ => if x = 0 then squareClass B else squareClass x

private lemma pointClass_neg {B : ℚ} (P : (Curve B).toAffine.Point) :
    pointClass (-P) = pointClass P := by
  cases P with
  | zero => rfl
  | some x y hy => rw [Affine.Point.neg_some]; rfl

private lemma pointClass_torsion {B : ℚ} (hB : B ≠ 0) :
    pointClass (torsionPoint hB) = squareClass B := by simp [pointClass, torsionPoint]

private lemma pointClass_torsion_add {B : ℚ} (hB : B ≠ 0) (P : (Curve B).toAffine.Point) :
    pointClass (torsionPoint hB + P) = squareClass B * pointClass P := by
  cases P with
  | zero =>
    rw [← Affine.Point.zero_def, add_zero, pointClass_torsion]
    change squareClass B = squareClass B * 1
    rw [mul_one]
  | some x y hy =>
    by_cases hx : x = 0
    · subst x
      rw [point_of_x_zero hB hy rfl, torsion_add_self, pointClass_torsion, squareClasses_mul_self]
      rfl
    · have hh : (Curve B).toAffine.addX 0 x ((Curve B).toAffine.slope 0 x 0 y) = B / x := by
        rw [Affine.slope_of_X_ne (Ne.symm hx)]
        simp [Affine.addX]
        have hxy := equation_iff.mp hy.1
        unfold OnCurve at hxy
        field_simp
        linear_combination hxy
      rw [torsionPoint, Affine.Point.add_of_X_ne (Ne.symm hx)]
      change (if _ = 0 then squareClass B else squareClass _) =
        squareClass B * (if x = 0 then squareClass B else squareClass x)
      rw [hh, ite_eq_right (div_ne_zero hB hx), ite_eq_right hx, squareClass_div hB hx]

private lemma pointClass_add {B : ℚ} (hB : B ≠ 0) (P Q : (Curve B).toAffine.Point) :
    pointClass (P + Q) = pointClass P * pointClass Q := by
  by_cases hz : P + Q = 0
  · have hq : Q = -P := eq_neg_of_add_eq_zero_right hz
    rw [hz, hq, pointClass_neg, squareClasses_mul_self]
    rfl
  by_cases ht : P + Q = torsionPoint hB
  · have hq : Q = torsionPoint hB + -P := by rw [← ht]; abel
    rw [ht, hq, pointClass_torsion_add, pointClass_neg, pointClass_torsion,
      mul_left_comm, squareClasses_mul_self, mul_one]
  cases P with
  | zero => simp [← Affine.Point.zero_def, pointClass]
  | some x y hy =>
    cases Q with
    | zero => simp [← Affine.Point.zero_def, pointClass]
    | some u v hv =>
      by_cases hx : x = 0
      · subst x
        rw [point_of_x_zero hB hy rfl, pointClass_torsion_add, pointClass_torsion]
      by_cases hu : u = 0
      · subst u
        rw [point_of_x_zero hB hv rfl, add_comm, pointClass_torsion_add,
          pointClass_torsion, mul_comm]
      have hxy : ¬(x = u ∧ y = (Curve B).toAffine.negY u v) :=
        fun hh ↦ hz (Affine.Point.add_of_Y_eq hh.1 hh.2)
      let W := (Curve B).toAffine
      let l := W.slope x u y v
      let z := W.addX x u l
      have hz' : z ≠ 0 := by
        intro he
        apply ht
        rw [Affine.Point.add_some hxy]
        exact point_of_x_zero hB _ he
      have hid : x * u * z = (y - l * x) ^ 2 := by
        have hh := congrArg (fun f : Polynomial ℚ ↦ f.eval 0)
          (Affine.addPolynomial_slope hy.1 hv.1 hxy)
        change (W.addPolynomial x y l).eval 0 =
          (-((Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C u) *
            (Polynomial.X - Polynomial.C z))).eval 0 at hh
        rw [Affine.addPolynomial_eq] at hh
        simp [Cubic.toPoly, W] at hh
        linear_combination -hh
      have hprod : (squareClass x * squareClass u) * squareClass z = 1 := by
        rw [← squareClass_mul hx hu, ← squareClass_mul (mul_ne_zero hx hu) hz']
        exact (squareClass_eq_one (mul_ne_zero (mul_ne_zero hx hu) hz')).mpr
          (hid ▸ IsSquare.sq (y - l * x))
      rw [Affine.Point.add_some hxy]
      change (if z = 0 then squareClass B else squareClass z) =
        (if x = 0 then squareClass B else squareClass x) *
        (if u = 0 then squareClass B else squareClass u)
      simp only [ite_eq_right hz', ite_eq_right hx, ite_eq_right hu]
      calc
        squareClass z = (squareClass x * squareClass u) *
            ((squareClass x * squareClass u) * squareClass z) := by
          rw [← mul_assoc, squareClasses_mul_self, one_mul]
        _ = _ := by rw [hprod, mul_one]

private noncomputable def descentMap {B : ℚ} (hB : B ≠ 0) :
    (Curve B).toAffine.Point →+ Additive SquareClasses where
  toFun P := Additive.ofMul (pointClass P)
  map_zero' := rfl
  map_add' := pointClass_add hB


private lemma descentMap_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hB : (-(2 * p * q : ℚ)) ≠ 0) :
    Finite (descentMap hB).range ∧
      Nat.card (descentMap hB).range ≤ 2 * (originalReps p q).length := by
  classical
  let B := -(2 * p * q : ℚ)
  let values (de : ℤ × ℤ) : List (Additive SquareClasses) :=
    [Additive.ofMul (squareClass (de.1 : ℚ)), Additive.ofMul (squareClass (B * de.1))]
  let l := (originalReps p q).flatMap values
  have hsubset (v : (descentMap hB).range) : (v : Additive SquareClasses) ∈ l.toFinset := by
    obtain ⟨P, hP⟩ := v.prop
    rw [← hP, List.mem_toFinset, List.mem_flatMap]
    have hbase : ((1 : ℤ), (p : ℤ) * q) ∈ originalReps p q := by
      simp [originalReps, signedFactors, admissible]
    have hbase' : (0 : Additive SquareClasses) ∈ values (1, (p : ℤ) * q) := by
      have h1 := (squareClass_eq_one (by norm_num : (1 : ℚ) ≠ 0)).mpr (by
        simp)
      change Additive.ofMul (1 : SquareClasses) ∈ _
      simp [values, h1]
    have hbase'' : Additive.ofMul (squareClass B) ∈ values (1, (p : ℤ) * q) := by
      simp [values]
    cases P with
    | zero => exact ⟨_, hbase, hbase'⟩
    | some x y hy =>
      by_cases hx : x = 0
      · subst x
        exact ⟨_, hbase, hbase''⟩
      · have heB : ((-2 * (p : ℤ) * q : ℤ) : ℚ) = B := by push_cast; dsimp [B]; ring
        have hxy : OnCurve (((-2 : ℤ) * (p : ℤ) * q : ℤ) : ℚ) x y := by
          rw [heB]
          exact equation_iff.mp hy.1
        obtain ⟨d, e, u, v, w, s, he, hm, hc, hw, hs⟩ :=
          normalized_point hp hq hp2 hq2 (.inl rfl) hx hxy
        have ⟨hdodd, heodd⟩ := odd_factors (odd_prime hp hp2) (odd_prime hq hq2) he
        have hloc := original_admissible hdodd heodd hc hw
        have hm' : (d, e) ∈ originalReps p q := by simpa [originalReps, hloc] using hm
        have hd0 : (d : ℚ) ≠ 0 := by
          exact_mod_cast (show d ≠ 0 from fun h ↦ hdodd (h ▸ dvd_zero _))
        rw [heB] at hs
        have hs0 : s ≠ 0 := by
          rintro rfl
          rcases hs with hs | hs
          · exact hx (by simpa using hs)
          · exact div_ne_zero (show B ≠ 0 from hB) hx
              (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using hs)
        refine ⟨(d, e), hm', ?_⟩
        change Additive.ofMul (if x = 0 then squareClass B else squareClass x) ∈ values (d, e)
        rw [ite_eq_right hx]
        rcases hs with hs | hs
        · have hcls := congrArg squareClass hs
          rw [squareClass_mul_sq hd0 hs0] at hcls
          simp [values, hcls]
        · have hcls := congrArg squareClass hs
          rw [squareClass_div hB hx, squareClass_mul_sq hd0 hs0] at hcls
          have hcls' : squareClass x = squareClass (B * (d : ℚ)) := by
            rw [squareClass_mul hB hd0, ← hcls, ← mul_assoc, squareClasses_mul_self, one_mul]
          simp [values, hcls']
  let f : (descentMap hB).range → l.toFinset := fun v ↦ ⟨v.val, hsubset v⟩
  have hf : Function.Injective f := fun a b hab ↦
    Subtype.ext (congrArg (fun v : l.toFinset ↦ (v : Additive SquareClasses)) hab)
  refine ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans ?_⟩
  have hlen (m : List (ℤ × ℤ)) : (m.flatMap values).length = 2 * m.length := by
    induction m with
    | nil => rfl
    | cons a m ih => simp [values, ih, Nat.mul_succ]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  refine (List.toFinset_card_le l).trans ?_
  exact (hlen _).le

/-! ### The second descent map on the kernel of `α` -/

-- For `(s ^ 2, Y)` on `y² = x³ - Dx`, this is the `x`-coordinate of a point over it on
-- `y² = x³ + 4Dx`; changing the sign of `s` replaces it by `4D` divided by it.
private noncomputable def xd (s Y : ℚ) : ℚ := 2 * (s ^ 2 + Y / s)

private lemma xd_aux {D s Y : ℚ} (hs : s ≠ 0) (hY : OnCurve (-D) (s ^ 2) Y) :
    (Y / s) ^ 2 = s ^ 4 - D := by
  unfold OnCurve at hY
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hs), hY]
  ring

private lemma xd_mul_neg {D s Y : ℚ} (hs : s ≠ 0) (hY : OnCurve (-D) (s ^ 2) Y) :
    xd s Y * xd (-s) Y = 4 * D := by
  have h := xd_aux hs hY
  unfold xd
  rw [div_neg]
  linear_combination -4 * h

private lemma xd_quad {D s Y : ℚ} (hs : s ≠ 0) (hY : OnCurve (-D) (s ^ 2) Y) :
    xd s Y ^ 2 - 4 * s ^ 2 * xd s Y + 4 * D = 0 := by
  have h := xd_aux hs hY
  unfold xd
  linear_combination 4 * h

private lemma xd_ne_zero {D s Y : ℚ} (hD : D ≠ 0) (hs : s ≠ 0) (hY : OnCurve (-D) (s ^ 2) Y) :
    xd s Y ≠ 0 := by
  intro h0
  have h := xd_quad hs hY
  rw [h0] at h
  exact hD (by linear_combination h / 4)

private lemma xd_onCurve {D s Y : ℚ} (hs : s ≠ 0) (hY : OnCurve (-D) (s ^ 2) Y) :
    OnCurve (4 * D) (xd s Y) (2 * s * xd s Y) := by
  have h := xd_quad hs hY
  unfold OnCurve
  linear_combination -xd s Y * h

private lemma squareClass_four_mul {D : ℚ} (hD : D ≠ 0) :
    squareClass (4 * D) = squareClass D := by
  rw [show 4 * D = D * 2 ^ 2 by ring]
  exact squareClass_mul_sq hD two_ne_zero

private lemma xd_class_neg {D s Y : ℚ} (hD : D ≠ 0) (hs : s ≠ 0) (hY : OnCurve (-D) (s ^ 2) Y) :
    squareClass (xd (-s) Y) = squareClass (xd s Y) * squareClass D := by
  have hY' : OnCurve (-D) ((-s) ^ 2) Y := by rwa [neg_sq]
  have h1 := xd_ne_zero hD hs hY
  have h2 := xd_ne_zero hD (neg_ne_zero.mpr hs) hY'
  have hm := congrArg squareClass (xd_mul_neg hs hY)
  rw [squareClass_mul h1 h2, squareClass_four_mul hD] at hm
  rw [← hm, ← mul_assoc, squareClasses_mul_self, one_mul]

private lemma class_pm {D s Y : ℚ} (hD : D ≠ 0) (hs : s ≠ 0) (hY : OnCurve (-D) (s ^ 2) Y)
    (h : squareClass (xd s Y) = 1 ∨ squareClass (xd (-s) Y) = 1) :
    (squareClass (xd s Y) = 1 ∨ squareClass (xd s Y) = squareClass D) ∧
      (squareClass (xd (-s) Y) = 1 ∨ squareClass (xd (-s) Y) = squareClass D) := by
  have hn := xd_class_neg hD hs hY
  rcases h with h | h
  · rw [hn, h, one_mul]
    exact ⟨.inl rfl, .inr rfl⟩
  · refine ⟨.inr ?_, .inl h⟩
    rw [h] at hn
    calc squareClass (xd s Y)
        = squareClass (xd s Y) * (squareClass D * squareClass D) := by
          rw [squareClasses_mul_self, mul_one]
      _ = squareClass (xd s Y) * squareClass D * squareClass D := by rw [mul_assoc]
      _ = squareClass D := by rw [← hn, one_mul]

-- Inverting the companion coordinate only changes its class by the factor `2pq`.
private lemma class_xd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    {s Y : ℚ} (hs : s ≠ 0) (hY : OnCurve (-(2 * p * q : ℚ)) (s ^ 2) Y) :
    ∃ d ∈ dualReps p q, squareClass (xd s Y) = squareClass (d : ℚ) ∨
      squareClass (xd s Y) = squareClass (d : ℚ) * squareClass (2 * p * q : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hD : (2 * p * q : ℚ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hp0) hq0
  have h8 : (8 * p * q : ℚ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp0) hq0
  have hX := xd_ne_zero hD hs hY
  have hc : OnCurve (8 * p * q) (xd s Y) (2 * s * xd s Y) := by
    have := xd_onCurve hs hY
    rwa [show (4 * (2 * p * q : ℚ)) = 8 * p * q by ring] at this
  have h8D : squareClass (8 * p * q : ℚ) = squareClass (2 * p * q : ℚ) := by
    rw [show (8 * p * q : ℚ) = 4 * (2 * p * q) by ring]
    exact squareClass_four_mul hD
  obtain ⟨d, t, hd, hdt⟩ := dual_squares hp hq hp2 hq2 hX hc
  have hdt0 : (d : ℚ) * t ^ 2 ≠ 0 := by
    rcases hdt with h | h
    · exact h ▸ hX
    · exact h ▸ div_ne_zero h8 hX
  have hd0 := left_ne_zero_of_mul hdt0
  have ht : t ≠ 0 := fun h ↦ hdt0 (by simp [h])
  refine ⟨d, hd, ?_⟩
  rcases hdt with hdt | hdt
  · exact .inl (by rw [hdt, squareClass_mul_sq hd0 ht])
  · right
    have hh := congrArg squareClass hdt
    rw [squareClass_div h8 hX, squareClass_mul_sq hd0 ht, h8D] at hh
    rw [mul_comm, ← hh, ← mul_assoc, squareClasses_mul_self, one_mul]

private lemma negY_ne {B x y : ℚ} (hy : y ≠ 0) : y ≠ (Curve B).toAffine.negY x y := by
  intro hn
  have hh : y = -y := by simpa [Affine.negY] using hn
  exact hy (by linarith)

private lemma xRep_double {B x y : ℚ} (h : (Curve B).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    (Affine.Point.some x y h + Affine.Point.some x y h).xRep =
      ![(x ^ 2 - B) ^ 2 / (4 * y ^ 2), 1] := by
  rw [Affine.Point.xRep_add_self_of_Y_ne h (negY_ne hy)]
  have hxy := equation_iff.mp h.1
  change y ^ 2 = x * (x ^ 2 + B) at hxy
  congr 1
  have hnum : x ^ 4 - (Curve B).toAffine.b₄ * x ^ 2 - 2 * (Curve B).toAffine.b₆ * x -
      (Curve B).toAffine.b₈ = (x ^ 2 - B) ^ 2 := by
    simp [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hden : 4 * x ^ 3 + (Curve B).toAffine.b₂ * x ^ 2 + 2 * (Curve B).toAffine.b₄ * x +
      (Curve B).toAffine.b₆ = 4 * y ^ 2 := by
    simp [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination -4 * hxy
  rw [hnum, hden]

private lemma isDouble_of {B : ℚ} (hB : B ≠ 0) {X Y : ℚ}
    (hXY : (Curve B).toAffine.Nonsingular X Y) {x y : ℚ} (hy : y ≠ 0) (hxy : OnCurve B x y)
    (he : X = (x ^ 2 - B) ^ 2 / (4 * y ^ 2)) :
    Affine.Point.some X Y hXY ∈ (nsmulAddMonoidHom 2).range := by
  have hns := nonsingular_of_onCurve hB hxy
  have hd := xRep_double hns hy
  rw [← he] at hd
  rcases Affine.Point.xRep_eq_xRep_iff.mp ((Affine.Point.xRep_some hXY).trans hd.symm) with
    he | he
  · exact ⟨Affine.Point.some x y hns, by simpa [two_nsmul] using he.symm⟩
  · exact ⟨-Affine.Point.some x y hns, by simpa [two_nsmul] using he.symm⟩

-- A square companion coordinate gives an explicit half of the point.
private lemma half_of_xd {D s Y : ℚ} (hD : D ≠ 0) (hs : s ≠ 0) (hY : OnCurve (-D) (s ^ 2) Y)
    (hsq : IsSquare (xd s Y)) :
    ∃ x y : ℚ, y ≠ 0 ∧ OnCurve (-D) x y ∧ s ^ 2 = (x ^ 2 - -D) ^ 2 / (4 * y ^ 2) := by
  obtain ⟨t, ht⟩ := hsq
  have hq := xd_quad hs hY
  rw [ht] at hq
  have hk : t ^ 2 * (t ^ 2 - 4 * s ^ 2) = -4 * D := by linear_combination hq
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hD (by linear_combination hk / 4)
  have h2 : t + 2 * s ≠ 0 := by
    intro h0
    rw [show t = -2 * s by linear_combination h0] at hk
    exact hD (by linear_combination hk / 4)
  have hx0 : t * (t + 2 * s) / 2 ≠ 0 := div_ne_zero (mul_ne_zero ht0 h2) two_ne_zero
  refine ⟨t * (t + 2 * s) / 2, t * (t * (t + 2 * s) / 2), mul_ne_zero ht0 hx0, ?_, ?_⟩
  · unfold OnCurve
    linear_combination (t * (t + 2 * s) / 2 / 4) * hk
  · rw [eq_div_iff (mul_ne_zero four_ne_zero (pow_ne_zero 2 (mul_ne_zero ht0 hx0)))]
    linear_combination
      (-((t * (t + 2 * s) / 2) ^ 2 + D + 2 * s * t * (t * (t + 2 * s) / 2)) / 4) * hk

private lemma mem_two_of_class {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {X Y : ℚ}
    (hXY : (Curve (-(2 * p * q : ℚ))).toAffine.Nonsingular X Y) {s : ℚ} (hs : s ≠ 0)
    (hX : X = s ^ 2)
    (hc : squareClass (xd s Y) = 1 ∨ squareClass (xd s Y) = squareClass (2 * p * q : ℚ)) :
    Affine.Point.some X Y hXY ∈ (nsmulAddMonoidHom 2).range := by
  have hD : (2 * p * q : ℚ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Nat.cast_ne_zero.mpr hp.ne_zero)) (Nat.cast_ne_zero.mpr hq.ne_zero)
  have hcurve : ∀ s' : ℚ, s' ^ 2 = X → OnCurve (-(2 * p * q : ℚ)) (s' ^ 2) Y := by
    intro s' hs'
    rw [hs']
    exact equation_iff.mp hXY.1
  have key : ∀ s' : ℚ, s' ≠ 0 → s' ^ 2 = X → squareClass (xd s' Y) = 1 →
      Affine.Point.some X Y hXY ∈ (nsmulAddMonoidHom 2).range := by
    intro s' hs' hs'X h1
    have hY := hcurve s' hs'X
    obtain ⟨x, y, hy, hxy, he⟩ := half_of_xd hD hs' hY
      ((squareClass_eq_one (xd_ne_zero hD hs' hY)).mp h1)
    exact isDouble_of (neg_ne_zero.mpr hD) hXY hy hxy (hs'X.symm.trans he)
  rcases hc with hc | hc
  · exact key s hs hX.symm hc
  · refine key (-s) (neg_ne_zero.mpr hs) (by rw [neg_sq, hX]) ?_
    rw [xd_class_neg hD hs (hcurve s hX.symm), hc, squareClasses_mul_self]

private lemma class_combine {a d x y : SquareClasses} (hx : x = a ∨ x = a * d)
    (hy : y = a ∨ y = a * d) : x * y = 1 ∨ x * y = d := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
  · exact .inl (squareClasses_mul_self a)
  · exact .inr (by rw [← mul_assoc, squareClasses_mul_self, one_mul])
  · exact .inr (by rw [mul_comm a d, mul_assoc, squareClasses_mul_self, mul_one])
  · exact .inl (by rw [mul_mul_mul_comm, squareClasses_mul_self, squareClasses_mul_self, one_mul])

private lemma xd_factor {l s₁ s₂ s₃ y : ℚ} (hs : s₁ ≠ 0) (hy : y = l * s₁ ^ 2 + s₁ * s₂ * s₃)
    (hl : l ^ 2 = s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) :
    xd s₁ y = (l + s₁ - s₂ + s₃) * (l + s₁ + s₂ - s₃) := by
  have h1 : y / s₁ = l * s₁ + s₂ * s₃ := by
    rw [div_eq_iff hs, hy]
    ring
  unfold xd
  rw [h1]
  linear_combination -hl

-- For three points on a line, with square roots of the `x`-coordinates chosen so that their
-- product is the intercept, the three companion coordinates multiply to a square.
private lemma secant_class {D l s₁ s₂ s₃ y₁ y₂ y₃ : ℚ} (hD : D ≠ 0) (hs₁ : s₁ ≠ 0)
    (hs₂ : s₂ ≠ 0) (hs₃ : s₃ ≠ 0) (h₁ : OnCurve (-D) (s₁ ^ 2) y₁)
    (h₂ : OnCurve (-D) (s₂ ^ 2) y₂) (h₃ : OnCurve (-D) (s₃ ^ 2) y₃)
    (hy₁ : y₁ = l * s₁ ^ 2 + s₁ * s₂ * s₃) (hy₂ : y₂ = l * s₂ ^ 2 + s₁ * s₂ * s₃)
    (hy₃ : y₃ = l * s₃ ^ 2 + s₁ * s₂ * s₃) (hl : l ^ 2 = s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) :
    squareClass (xd s₃ y₃) = squareClass (xd s₁ y₁) * squareClass (xd s₂ y₂) := by
  have e₁ : xd s₁ y₁ = (l + s₁ - s₂ + s₃) * (l + s₁ + s₂ - s₃) := xd_factor hs₁ hy₁ hl
  have e₂ : xd s₂ y₂ = (l - s₁ + s₂ + s₃) * (l + s₁ + s₂ - s₃) := by
    rw [xd_factor (s₁ := s₂) (s₂ := s₁) (s₃ := s₃) hs₂ (by rw [hy₂]; ring) (by rw [hl]; ring)]
    ring
  have e₃ : xd s₃ y₃ = (l - s₁ + s₂ + s₃) * (l + s₁ - s₂ + s₃) := by
    rw [xd_factor (s₁ := s₃) (s₂ := s₁) (s₃ := s₂) hs₃ (by rw [hy₃]; ring) (by rw [hl]; ring)]
    ring
  have n₁ := xd_ne_zero hD hs₁ h₁
  have n₂ := xd_ne_zero hD hs₂ h₂
  have n₃ := xd_ne_zero hD hs₃ h₃
  rw [e₁] at n₁
  rw [e₂] at n₂
  rw [e₃] at n₃
  have hc : l + s₁ + s₂ - s₃ ≠ 0 := right_ne_zero_of_mul n₁
  rw [e₁, e₂, e₃, ← squareClass_mul n₁ n₂, ← squareClass_mul_sq n₃ hc]
  congr 1
  ring

private lemma secant_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {s₁ s₂ y₁ y₂ l x₃ y₃ : ℚ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hx₃ : x₃ ≠ 0)
    (h₁ : OnCurve (-(2 * p * q : ℚ)) (s₁ ^ 2) y₁) (h₂ : OnCurve (-(2 * p * q : ℚ)) (s₂ ^ 2) y₂)
    (hns₃ : (Curve (-(2 * p * q : ℚ))).toAffine.Nonsingular x₃ y₃)
    (hl : l * (s₁ ^ 2 - s₂ ^ 2) = y₁ - y₂) (hx₃' : x₃ = l ^ 2 - s₁ ^ 2 - s₂ ^ 2)
    (hy₃ : y₃ = l * (x₃ - s₁ ^ 2) + y₁) (hid : s₁ ^ 2 * s₂ ^ 2 * x₃ = (y₁ - l * s₁ ^ 2) ^ 2)
    {a : SquareClasses} (c₁ : squareClass (xd s₁ y₁) = a ∨
      squareClass (xd s₁ y₁) = a * squareClass (2 * p * q : ℚ))
    (c₂ : squareClass (xd s₂ y₂) = a ∨
      squareClass (xd s₂ y₂) = a * squareClass (2 * p * q : ℚ)) :
    Affine.Point.some x₃ y₃ hns₃ ∈ (nsmulAddMonoidHom 2).range := by
  have hD : (2 * p * q : ℚ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Nat.cast_ne_zero.mpr hp.ne_zero)) (Nat.cast_ne_zero.mpr hq.ne_zero)
  have hs₁₂ : s₁ * s₂ ≠ 0 := mul_ne_zero hs₁ hs₂
  have hν : y₁ - l * s₁ ^ 2 ≠ 0 := by
    intro h0
    rw [h0] at hid
    have : s₁ ^ 2 * s₂ ^ 2 * x₃ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs₁) (pow_ne_zero 2 hs₂)) hx₃
    exact this (by rw [hid]; ring)
  obtain ⟨s₃, hs₃e⟩ : ∃ s₃ : ℚ, s₃ = (y₁ - l * s₁ ^ 2) / (s₁ * s₂) := ⟨_, rfl⟩
  have hs₃ : s₃ ≠ 0 := by rw [hs₃e]; exact div_ne_zero hν hs₁₂
  have hprod : s₁ * s₂ * s₃ = y₁ - l * s₁ ^ 2 := by
    rw [hs₃e]
    field_simp
  have hsq : x₃ = s₃ ^ 2 := by
    rw [hs₃e, div_pow, eq_div_iff (pow_ne_zero 2 hs₁₂)]
    linear_combination hid
  have h₃ : OnCurve (-(2 * p * q : ℚ)) (s₃ ^ 2) y₃ := by
    rw [← hsq]
    exact equation_iff.mp hns₃.1
  have hy₁' : y₁ = l * s₁ ^ 2 + s₁ * s₂ * s₃ := by rw [hprod]; ring
  have hy₂' : y₂ = l * s₂ ^ 2 + s₁ * s₂ * s₃ := by rw [hprod]; linear_combination hl
  have hy₃' : y₃ = l * s₃ ^ 2 + s₁ * s₂ * s₃ := by rw [hprod, ← hsq, hy₃]; ring
  have hl' : l ^ 2 = s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 := by rw [← hsq, hx₃']; ring
  have hc₃ := secant_class hD hs₁ hs₂ hs₃ h₁ h₂ h₃ hy₁' hy₂' hy₃' hl'
  have hcomb := class_combine c₁ c₂
  rw [← hc₃] at hcomb
  exact mem_two_of_class hp hq hns₃ hs₃ hsq hcomb

private lemma ker_point {B x y : ℚ} (hB : B ≠ 0) (hBn : ¬IsSquare B)
    (hy : (Curve B).toAffine.Nonsingular x y)
    (hk : Affine.Point.some x y hy ∈ (descentMap hB).ker) : x ≠ 0 ∧ IsSquare x := by
  change pointClass (.some x y hy) = 1 at hk
  by_cases hx : x = 0
  · subst x
    exact (hBn ((squareClass_eq_one hB).mp hk)).elim
  · exact ⟨hx, (squareClass_eq_one hx).mp (by simpa [pointClass, hx] using hk)⟩

-- Equal companion labels give the same coset modulo doubles, including for a vertical line.
private lemma sum_mem_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hB : (-(2 * p * q : ℚ)) ≠ 0) (hBn : ¬IsSquare (-(2 * p * q : ℚ)))
    {s₁ s₂ y₁ y₂ : ℚ}
    {hy₁ : (Curve (-(2 * p * q : ℚ))).toAffine.Nonsingular (s₁ ^ 2) y₁}
    {hy₂ : (Curve (-(2 * p * q : ℚ))).toAffine.Nonsingular (s₂ ^ 2) y₂}
    (h₁ : Affine.Point.some _ _ hy₁ ∈ (descentMap hB).ker)
    (h₂ : Affine.Point.some _ _ hy₂ ∈ (descentMap hB).ker)
    {a : SquareClasses} (c₁ : squareClass (xd s₁ y₁) = a ∨
      squareClass (xd s₁ y₁) = a * squareClass (2 * p * q : ℚ))
    (c₂ : squareClass (xd s₂ y₂) = a ∨
      squareClass (xd s₂ y₂) = a * squareClass (2 * p * q : ℚ)) :
    Affine.Point.some _ _ hy₁ + Affine.Point.some _ _ hy₂ ∈ (nsmulAddMonoidHom 2).range := by
  let W := (Curve (-(2 * p * q : ℚ))).toAffine
  have hs₁ : s₁ ≠ 0 := fun h0 ↦ (ker_point hB hBn hy₁ h₁).1 (by simp [h0])
  have hs₂ : s₂ ≠ 0 := fun h0 ↦ (ker_point hB hBn hy₂ h₂).1 (by simp [h0])
  by_cases hx : s₁ ^ 2 = s₂ ^ 2
  · rcases (Affine.Point.X_eq_iff (h₁ := hy₁) (h₂ := hy₂)).mp hx with he | he
    · rw [he]
      exact ⟨Affine.Point.some _ _ hy₂, by simp [two_nsmul]⟩
    · rw [he, neg_add_cancel]
      exact zero_mem _
  have hxy : ¬(s₁ ^ 2 = s₂ ^ 2 ∧ y₁ = W.negY (s₂ ^ 2) y₂) := fun hh ↦ hx hh.1
  have hns₃ := Affine.nonsingular_negAdd hy₁ hy₂ hxy
  have hP₃ : Affine.Point.some _ _ hns₃ ∈ (descentMap hB).ker := by
    have hsum := add_mem h₁ h₂
    rw [Affine.Point.add_of_X_ne' hx] at hsum
    exact neg_mem_iff.mp hsum
  obtain ⟨hx₃, -⟩ := ker_point hB hBn hns₃ hP₃
  rw [Affine.Point.add_of_X_ne' hx]
  refine neg_mem ?_
  let l := W.slope (s₁ ^ 2) (s₂ ^ 2) y₁ y₂
  let x₃ := W.addX (s₁ ^ 2) (s₂ ^ 2) l
  have hl : l * (s₁ ^ 2 - s₂ ^ 2) = y₁ - y₂ := by
    change W.slope (s₁ ^ 2) (s₂ ^ 2) y₁ y₂ * (s₁ ^ 2 - s₂ ^ 2) = y₁ - y₂
    rw [Affine.slope_of_X_ne hx]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
  have hx₃' : x₃ = l ^ 2 - s₁ ^ 2 - s₂ ^ 2 := by simp [x₃, W, Affine.addX]
  have hid : s₁ ^ 2 * s₂ ^ 2 * x₃ = (y₁ - l * s₁ ^ 2) ^ 2 := by
    have hh := congrArg (fun f : Polynomial ℚ ↦ f.eval 0)
      (Affine.addPolynomial_slope hy₁.1 hy₂.1 hxy)
    change (W.addPolynomial (s₁ ^ 2) y₁ l).eval 0 =
      (-((Polynomial.X - Polynomial.C (s₁ ^ 2)) * (Polynomial.X - Polynomial.C (s₂ ^ 2)) *
        (Polynomial.X - Polynomial.C x₃))).eval 0 at hh
    rw [Affine.addPolynomial_eq] at hh
    simp [Cubic.toPoly, W] at hh
    linear_combination -hh
  exact secant_mem hp hq hs₁ hs₂ hx₃ (equation_iff.mp hy₁.1) (equation_iff.mp hy₂.1) hns₃ hl
    hx₃' rfl hid c₁ c₂

-- Choose one companion label for each coset in ker(α)/2E. No canonical choice of a square
-- root is needed: the secant argument suffices to prove that the chosen labels are distinct.
private lemma relIndex_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hB : (-(2 * p * q : ℚ)) ≠ 0) (hBn : ¬IsSquare (-(2 * p * q : ℚ))) :
    let D := (nsmulAddMonoidHom (α := (Curve (-(2 * p * q : ℚ))).toAffine.Point) 2).range
    let K := (descentMap hB).ker
    Finite (K ⧸ D.addSubgroupOf K) ∧ D.relIndex K ≤ (dualReps p q).length := by
  classical
  let W := (Curve (-(2 * p * q : ℚ))).toAffine
  let D := (nsmulAddMonoidHom (α := W.Point) 2).range
  let K := (descentMap hB).ker
  let Q := K ⧸ D.addSubgroupOf K
  let L := (dualReps p q).toFinset
  let label (P : W.Point) (d : ℤ) : Prop :=
    (P ∈ D ∧ d = 1) ∨ (d ≠ 1 ∧ ∃ (s y : ℚ) (hy : W.Nonsingular (s ^ 2) y),
      P = .some _ _ hy ∧ (squareClass (xd s y) = squareClass (d : ℚ) ∨
        squareClass (xd s y) = squareClass (d : ℚ) * squareClass (2 * p * q : ℚ)))
  have exists_label (P : W.Point) (hP : P ∈ K) : ∃ d : L, label P d := by
    by_cases hn : P ∈ D
    · exact ⟨⟨1, by simp [L, dualReps]⟩, .inl ⟨hn, rfl⟩⟩
    obtain _ | ⟨x, y, hy⟩ := P
    · exact (hn (zero_mem _)).elim
    obtain ⟨hx, s, hs⟩ := ker_point hB hBn hy hP
    rw [← sq] at hs
    subst x
    have hs0 : s ≠ 0 := fun h ↦ hx (by simp [h])
    obtain ⟨d, hd, hc⟩ := class_xd hp hq hp2 hq2 hs0 (equation_iff.mp hy.1)
    refine ⟨⟨d, List.mem_toFinset.mpr hd⟩, .inr ⟨?_, s, y, hy, rfl, hc⟩⟩
    intro hd1
    change d = 1 at hd1
    have h1 := (squareClass_eq_one (one_ne_zero : (1 : ℚ) ≠ 0)).mpr (by simp)
    exact hn (mem_two_of_class hp hq hy hs0 rfl (by simpa [hd1, h1] using hc))
  have cover (z : Q) : ∃ d : L, ∃ k : K, (QuotientAddGroup.mk k : Q) = z ∧ label k d := by
    obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨d, hd⟩ := exists_label k k.2
    exact ⟨d, k, rfl, hd⟩
  choose f hf using cover
  have inj : Function.Injective f := by
    intro z w he
    obtain ⟨k, hk, h₁⟩ := hf z
    obtain ⟨l, hl, h₂⟩ := hf w
    rw [he] at h₁
    rw [← hk, ← hl]
    refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_addSubgroupOf.mpr ?_)
    rw [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    have hsum : (k : W.Point) + l ∈ D := by
      have hk' := k.2
      have hl' := l.2
      rcases h₁ with ⟨hkD, hk1⟩ | ⟨hk1, s, y, hy, he₁, hc₁⟩ <;>
        rcases h₂ with ⟨hlD, hl1⟩ | ⟨hl1, t, v, hv, he₂, hc₂⟩
      · exact add_mem hkD hlD
      · exact (hl1 hk1).elim
      · exact (hk1 hl1).elim
      · rw [he₁] at hk' ⊢
        rw [he₂] at hl' ⊢
        exact sum_mem_two hp hq hB hBn hk' hl' hc₁ hc₂
    have hdouble : 2 • (k : W.Point) ∈ D := ⟨k, rfl⟩
    rw [show -(k : W.Point) + l = k.val + l.val - 2 • k.val by abel]
    exact sub_mem hsum hdouble
  refine ⟨Finite.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact List.toFinset_card_le _

-- The companion coordinate of a double is a square up to the factor `2pq`.
private lemma class_of_double {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {X Y : ℚ}
    (hXY : (Curve (-(2 * p * q : ℚ))).toAffine.Nonsingular X Y) {s : ℚ} (hs : s ≠ 0)
    (hX : X = s ^ 2) (hm : Affine.Point.some X Y hXY ∈ (nsmulAddMonoidHom 2).range) :
    squareClass (xd s Y) = 1 ∨ squareClass (xd s Y) = squareClass (2 * p * q : ℚ) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hDpos : (0 : ℚ) < 2 * p * q := by positivity
  have hD := hDpos.ne'
  obtain ⟨R, hR⟩ := hm
  change 2 • R = _ at hR
  by_cases hR0 : R = 0
  · rw [hR0] at hR
    exact absurd (hR.symm.trans (nsmul_zero 2)) (Affine.Point.some_ne_zero _)
  obtain _ | ⟨x, y, hxy⟩ := R
  · exact absurd rfl hR0
  have hc := equation_iff.mp hxy.1
  change y ^ 2 = x * (x ^ 2 + -(2 * p * q : ℚ)) at hc
  by_cases hy : y = 0
  · rw [two_nsmul, Affine.Point.add_self_of_Y_eq (by simp [Affine.negY, hy])] at hR
    exact absurd hR.symm (Affine.Point.some_ne_zero _)
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy (pow_eq_zero_iff two_ne_zero |>.mp (by rw [hc]; ring))
  have hd := xRep_double hxy hy
  rw [← two_nsmul, hR, Affine.Point.xRep_some] at hd
  have hXv : X = (x ^ 2 - -(2 * p * q : ℚ)) ^ 2 / (4 * y ^ 2) := congrFun hd 0
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℚ, s₀ * (2 * y) = x ^ 2 + 2 * p * q :=
    ⟨(x ^ 2 + 2 * p * q) / (2 * y), div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hy)⟩
  have hs₀0 : s₀ ≠ 0 := by
    rintro rfl
    have : (0 : ℚ) < x ^ 2 + 2 * p * q := by positivity
    linarith
  have hXs : X = s₀ ^ 2 := by
    rw [hXv, div_eq_iff (mul_ne_zero four_ne_zero (pow_ne_zero 2 hy))]
    linear_combination (-(x ^ 2 + 2 * p * q + s₀ * (2 * y))) * hs₀
  have hY₀ : OnCurve (-(2 * p * q : ℚ)) (s₀ ^ 2) Y := by
    rw [← hXs]
    exact equation_iff.mp hXY.1
  obtain ⟨a, ha⟩ : ∃ a : ℚ, a * x = y := ⟨y / x, div_mul_cancel₀ y hx⟩
  have ha0 : a ^ 2 ≠ 0 := pow_ne_zero 2 (fun h0 ↦ hy (by rw [← ha, h0, zero_mul]))
  have hE : (a ^ 2 / 2 - s₀ ^ 2) ^ 2 = s₀ ^ 4 - 2 * p * q := by
    have h4 : 4 * x ^ 4 * ((a ^ 2 / 2 - s₀ ^ 2) ^ 2 - (s₀ ^ 4 - 2 * p * q)) = 0 := by
      linear_combination (y ^ 2 + x * (x ^ 2 - 2 * p * q)) * hc +
        (x * a + y) * (x ^ 2 * a ^ 2 + y ^ 2 - 4 * x ^ 2 * s₀ ^ 2) * ha -
        x ^ 2 * (2 * y * s₀ + x ^ 2 + 2 * p * q) * hs₀
    have h5 := (mul_eq_zero.mp h4).resolve_left (mul_ne_zero four_ne_zero (pow_ne_zero 4 hx))
    linear_combination h5
  have hsq : IsSquare (a ^ 2) := ⟨a, sq a⟩
  have base : squareClass (xd s₀ Y) = 1 ∨ squareClass (xd (-s₀) Y) = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((xd_aux hs₀0 hY₀).trans hE.symm) with hu | hu
    · left
      have : xd s₀ Y = a ^ 2 := by
        unfold xd
        rw [hu]
        ring
      rw [this]
      exact (squareClass_eq_one ha0).mpr hsq
    · right
      have : xd (-s₀) Y = a ^ 2 := by
        unfold xd
        rw [div_neg, hu]
        ring
      rw [this]
      exact (squareClass_eq_one ha0).mpr hsq
  have hpm := class_pm hD hs₀0 hY₀ base
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hX.symm.trans hXs) with rfl | rfl
  · exact hpm.1
  · exact hpm.2

/-! ### Torsion and the index of `2E(ℚ)` -/

private lemma two_torsion {B : ℚ} (hB : B ≠ 0) (hBs : ¬IsSquare (-B))
    (u : (Curve B).toAffine.Point) (hu : 2 • u = 0) : u = 0 ∨ u = torsionPoint hB := by
  obtain _ | ⟨x, y, hxy⟩ := u
  · exact .inl rfl
  right
  by_cases hy : y = 0
  · subst hy
    have hc := equation_iff.mp hxy.1
    change (0 : ℚ) ^ 2 = x * (x ^ 2 + B) at hc
    rcases mul_eq_zero.mp (by linear_combination -hc : x * (x ^ 2 + B) = 0) with hx | hx
    · exact point_of_x_zero hB hxy hx
    · exact (hBs ⟨x, by linear_combination -hx⟩).elim
  · rw [two_nsmul, Affine.Point.add_self_of_Y_ne (negY_ne hy)] at hu
    exact absurd hu (Affine.Point.some_ne_zero _)

private lemma not_double_torsion {B : ℚ} (hB : B < 0) (u : (Curve B).toAffine.Point) :
    2 • u ≠ torsionPoint hB.ne := by
  intro hu
  by_cases hu0 : u = 0
  · rw [hu0] at hu
    exact Affine.Point.some_ne_zero _ (hu.symm.trans (nsmul_zero 2))
  obtain _ | ⟨x, y, hxy⟩ := u
  · exact absurd rfl hu0
  by_cases hy : y = 0
  · rw [two_nsmul, Affine.Point.add_self_of_Y_eq (by simp [Affine.negY, hy])] at hu
    exact Affine.Point.some_ne_zero _ hu.symm
  have hd := xRep_double hxy hy
  rw [← two_nsmul, hu] at hd
  have h0 : (0 : ℚ) = (x ^ 2 - B) ^ 2 / (4 * y ^ 2) := congrFun hd 0
  rw [eq_div_iff (mul_ne_zero four_ne_zero (pow_ne_zero 2 hy)), zero_mul] at h0
  have hpos : 0 < x ^ 2 - B := by linarith [sq_nonneg x]
  have := pow_pos hpos 2
  linarith

private lemma torsion_cases {G : Type*} [AddCommGroup G] {T : G}
    (h2 : ∀ u : G, 2 • u = 0 → u = 0 ∨ u = T) (h4 : ∀ u : G, 2 • u ≠ T) {s : G}
    (hs : s ∈ Submodule.torsion ℤ G) :
    s ∈ (nsmulAddMonoidHom (α := G) 2).range ∨
      s - T ∈ (nsmulAddMonoidHom (α := G) 2).range := by
  have hpow : ∀ k : ℕ, ∀ u : G, 2 ^ k • u = 0 → u = 0 ∨ u = T := by
    intro k
    induction k with
    | zero => exact fun u hu ↦ .inl (by simpa using hu)
    | succ k ih =>
      intro u hu
      rcases ih (2 • u) (by rw [← mul_smul, ← pow_succ]; exact hu) with h | h
      · exact h2 u h
      · exact (h4 u h).elim
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff s).mp hs
  have hz : (a : ℤ) • s = 0 := ha
  have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero a
  have hn : (a : ℤ).natAbs • s = 0 := by
    rcases Int.natAbs_eq (a : ℤ) with h | h
    · rw [h, natCast_zsmul] at hz
      exact hz
    · rw [h, neg_smul, neg_eq_zero, natCast_zsmul] at hz
      exact hz
  obtain ⟨k, m, ⟨j, rfl⟩, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr ha0)
  rw [hkm, mul_smul] at hn
  rcases hpow k _ hn with h | h
  · refine .inl ⟨-(j • s), ?_⟩
    change 2 • -(j • s) = s
    rw [smul_neg, ← mul_smul]
    rw [add_smul, one_smul] at h
    exact neg_eq_of_add_eq_zero_right h
  · refine .inr ⟨-(j • s), ?_⟩
    change 2 • -(j • s) = s - T
    rw [smul_neg, ← mul_smul, ← h, add_smul, one_smul]
    abel

-- With `2`-primary torsion `{0, T}`, the index of `2G` is `2 ^ (rank + 1)`.
private lemma card_quot {G : Type*} [AddCommGroup G] [Module.Finite ℤ G] {T : G}
    (hT : 2 • T = 0) (hT' : T ∉ (nsmulAddMonoidHom (α := G) 2).range)
    (h2 : ∀ u : G, 2 • u = 0 → u = 0 ∨ u = T) (h4 : ∀ u : G, 2 • u ≠ T)
    [Finite (G ⧸ (nsmulAddMonoidHom (α := G) 2).range)] :
    Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 2).range) = 2 * 2 ^ Module.finrank ℤ G := by
  classical
  let S := Submodule.torsion ℤ G
  let r := Module.finrank ℤ G
  let e : (G ⧸ S) ≃ₗ[ℤ] (Fin r → ℤ) :=
    (Module.finBasisOfFinrankEq ℤ (G ⧸ S)
      (finrank_quotient_eq_of_le_torsion le_rfl)).equivFun
  let cast : (Fin r → ℤ) →+ (Fin r → ZMod 2) :=
    AddMonoidHom.pi fun i ↦ (Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom _ i)
  let f := cast.comp (e.toAddEquiv.toAddMonoidHom.comp S.mkQ.toAddMonoidHom)
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨x, hx⟩ := S.mkQ_surjective (e.symm fun i ↦ (a i).val)
    refine ⟨x, funext fun i ↦ ?_⟩
    change ((e (S.mkQ x) i : ℤ) : ZMod 2) = a i
    rw [hx, e.apply_symm_apply]
    simp
  let D := (nsmulAddMonoidHom (α := G) 2).range
  have hD : D ≤ f.ker := by
    intro y hy
    obtain ⟨x, hx⟩ := AddMonoidHom.mem_range.mp hy
    change 2 • x = y at hx
    change f y = 0
    rw [← hx, map_nsmul]
    ext i
    change (2 : ℕ) • f x i = 0
    rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]
  let F : G ⧸ D →+ (Fin r → ZMod 2) := QuotientAddGroup.lift D f hD
  have hF : Function.Surjective F := by
    intro a
    obtain ⟨x, rfl⟩ := hf a
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  have hT0 : S.mkQ T = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨⟨2, by norm_num⟩, ?_⟩
    change (2 : ℤ) • T = 0
    exact_mod_cast hT
  have hTk : (QuotientAddGroup.mk T : G ⧸ D) ∈ F.ker := by
    change f T = 0
    simp [f, hT0]
  have hne : (⟨QuotientAddGroup.mk T, hTk⟩ : F.ker) ≠ 0 := by
    intro he
    apply hT'
    exact (QuotientAddGroup.eq_zero_iff T).mp (congrArg Subtype.val he)
  have ht : 2 ≤ Nat.card F.ker := by
    have : Nontrivial F.ker := ⟨⟨_, 0, hne⟩⟩
    exact Finite.one_lt_card
  have key : ∀ z : F.ker, z = 0 ∨ z = ⟨_, hTk⟩ := by
    rintro ⟨z, hz⟩
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective z
    change f g = 0 at hz
    have hdvd : ∀ i, (2 : ℤ) ∣ e (S.mkQ g) i := by
      intro i
      have hi := congrFun hz i
      change ((e (S.mkQ g) i : ℤ) : ZMod 2) = 0 at hi
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hi
    let c : Fin r → ℤ := fun i ↦ e (S.mkQ g) i / 2
    have hc : e (S.mkQ g) = 2 • c := funext fun i ↦ by
      simp only [Pi.smul_apply, c]
      exact (Int.mul_ediv_cancel' (hdvd i)).symm
    obtain ⟨h, hh⟩ := S.mkQ_surjective (e.symm c)
    have hS : g - 2 • h ∈ S := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_nsmul S.mkQ, hh,
        ← map_nsmul e.symm, ← hc, e.symm_apply_apply, sub_self]
    have h2h : 2 • h ∈ D := ⟨h, rfl⟩
    rcases torsion_cases h2 h4 hS with h1 | h1
    · left
      apply Subtype.ext
      change (QuotientAddGroup.mk g : G ⧸ D) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      have : g = (g - 2 • h) + 2 • h := by abel
      rw [this]
      exact add_mem h1 h2h
    · right
      apply Subtype.ext
      change (QuotientAddGroup.mk g : G ⧸ D) = QuotientAddGroup.mk T
      rw [QuotientAddGroup.eq]
      have : -g + T = -((g - 2 • h - T) + 2 • h) := by abel
      rw [this]
      exact neg_mem (add_mem h1 h2h)
  have hle : Nat.card F.ker ≤ 2 := by
    let g : Bool → F.ker := fun b ↦ if b then ⟨_, hTk⟩ else 0
    have hg : Function.Surjective g := by
      intro z
      rcases key z with hz | hz
      · exact ⟨false, by simp [g, hz]⟩
      · exact ⟨true, by simp [g, hz]⟩
    simpa using Nat.card_le_card_of_surjective g hg
  have hmul := AddSubgroup.card_ker_mul_card_range F
  rw [AddMonoidHom.range_eq_top_of_surjective _ hF, AddSubgroup.card_top] at hmul
  have hpow : Nat.card (Fin r → ZMod 2) = 2 ^ r := by simp
  rw [hpow] at hmul
  rw [← hmul, show Nat.card F.ker = 2 by omega]

private lemma not_isSquare_prime_mul {l : ℕ} (hl : l.Prime) {n : ℕ} (hn : ¬l ∣ n) :
    ¬IsSquare ((l : ℚ) * n) := by
  let : Fact l.Prime := ⟨hl⟩
  rintro ⟨w, hw⟩
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h ↦ hn (h ▸ dvd_zero _))
  have hl0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hl0 hn0 (by rw [hw, mul_zero])
  have hv := congrArg (padicValRat l) hw
  rw [padicValRat.mul hl0 hn0, padicValRat.mul hw0 hw0, padicValRat.self hl.one_lt,
    padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hn] at hv
  omega

private lemma not_isSquare_mul_sq {a s : ℚ} (hs : s ≠ 0) (h : ¬IsSquare a) :
    ¬IsSquare (a * s ^ 2) := by
  rintro ⟨r, hr⟩
  apply h
  refine ⟨r / s, ?_⟩
  field_simp
  linear_combination hr

private lemma squareClass_ne {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (h : ¬IsSquare (a * b)) :
    squareClass a ≠ squareClass b := by
  intro he
  apply h
  rw [← squareClass_eq_one (mul_ne_zero ha hb), squareClass_mul ha hb, he,
    squareClasses_mul_self]

private lemma not_isSquare_of_neg {a : ℚ} (ha : a < 0) : ¬IsSquare a :=
  fun hs ↦ ha.not_ge hs.nonneg

-- The two indices in the descent multiply to twice the size of the free part modulo two.
private lemma rank_formula {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : p ≠ 2) (hBneg : (-(2 * p * q : ℚ)) < 0)
    [Finite (descentMap hBneg.ne).range]
    [Finite ((descentMap hBneg.ne).ker ⧸ (nsmulAddMonoidHom 2).range.addSubgroupOf
      (descentMap hBneg.ne).ker)] :
    (nsmulAddMonoidHom 2).range.relIndex (descentMap hBneg.ne).ker *
      Nat.card (descentMap hBneg.ne).range =
      2 * 2 ^ Module.finrank ℤ (Curve (-(2 * p * q : ℚ))).toAffine.Point := by
  classical
  have hB : (-(2 * p * q : ℚ)) ≠ 0 := hBneg.ne
  have hBn : ¬IsSquare (-(2 * p * q : ℚ)) := not_isSquare_of_neg hBneg
  have hDn : ¬IsSquare (2 * p * q : ℚ) := by
    have := not_isSquare_prime_mul hp (n := 2 * q) (fun hd ↦ (hp.dvd_mul.mp hd).elim
      (fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2))
      (fun h3 ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h3)))
    rw [show (p : ℚ) * ((2 * q : ℕ) : ℚ) = 2 * p * q by push_cast; ring] at this
    exact this
  let W := (Curve (-(2 * p * q : ℚ))).toAffine
  let T : W.Point := torsionPoint hB
  have hDK : (nsmulAddMonoidHom (α := W.Point) 2).range ≤ (descentMap hB).ker := by
    rintro P ⟨Q, rfl⟩
    change descentMap hB (2 • Q) = 0
    rw [two_nsmul, map_add]
    exact squareClasses_mul_self (pointClass Q)
  have hKidx : (descentMap hB).ker.index = Nat.card (descentMap hB).range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (descentMap hB)).toEquiv
  have hidx := AddSubgroup.relIndex_mul_index hDK
  rw [hKidx] at hidx
  have hrel : 0 < (nsmulAddMonoidHom (α := W.Point) 2).range.relIndex (descentMap hB).ker :=
    Nat.card_pos
  have hcard : 0 < Nat.card (descentMap hB).range := Nat.card_pos
  have hidx0 : (nsmulAddMonoidHom (α := W.Point) 2).range.index ≠ 0 := by
    rw [← hidx]
    positivity
  have : Finite (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) :=
    Nat.finite_of_card_ne_zero hidx0
  let : W.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    have hΔ : W.Δ = -64 * (-(2 * p * q : ℚ)) ^ 3 := by
      simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hB)
  obtain ⟨C, hC⟩ := Affine.approx_parallelogram_law W
  have hindex : (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex :=
    AddSubgroup.finiteIndex_of_finite_quotient
  let : AddGroup.FG W.Point := AddCommGroup.fg_of_descent' (h := Affine.Point.naiveHeight)
    hindex (fun P ↦ P.naiveHeight_eq_logHeight.symm ▸ Height.logHeight_nonneg P.xRep) hC
  let : Module.Finite ℤ W.Point := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have hT : 2 • T = 0 := by rw [two_nsmul]; exact torsion_add_self hB
  have hT' : T ∉ (nsmulAddMonoidHom (α := W.Point) 2).range := by
    intro hh
    have hk := hDK hh
    change pointClass (torsionPoint hB) = 1 at hk
    exact hBn ((squareClass_eq_one hB).mp (pointClass_torsion hB ▸ hk))
  have hcq := card_quot (G := W.Point) hT hT'
    (two_torsion hB (by simpa using hDn)) (not_double_torsion hBneg)
  change (nsmulAddMonoidHom (α := W.Point) 2).range.index = _ at hcq
  rw [← hidx] at hcq
  exact hcq

private lemma rank_le_five {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    Module.finrank ℤ (Curve (-(2 * p * q : ℚ))).toAffine.Point ≤ 5 := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hBneg : (-(2 * p * q : ℚ)) < 0 := by apply neg_neg_of_pos; positivity
  obtain ⟨hfin, hcard⟩ := descentMap_bound hp hq hp2 hq2 hBneg.ne
  obtain ⟨hfin', hrel⟩ := relIndex_bound hp hq hp2 hq2 hBneg.ne (not_isSquare_of_neg hBneg)
  have h₁ : (originalReps p q).length ≤ 8 := List.length_filter_le _ _
  have h₂ : (dualReps p q).length ≤ 4 := List.length_filter_le _ _
  have h := Nat.mul_le_mul (hrel.trans h₂) (hcard.trans (Nat.mul_le_mul_left 2 h₁))
  rw [rank_formula hp hq hpq hp2 hBneg] at h
  by_contra! hlt
  have : 2 ^ 6 ≤ 2 ^ Module.finrank ℤ (Curve (-(2 * p * q : ℚ))).toAffine.Point :=
    Nat.pow_le_pow_right (by decide) hlt
  omega

-- Rank bounds `2 ≤ r ≤ 3` from the index of `2E(ℚ)`.
private lemma main_bounds {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hp8 : p % 8 = 1)
    (hqp : q = 2 * p + 9) (hm : m ^ 2 = p + 8 * q) :
    2 ≤ Module.finrank ℤ (Curve (-(2 * p * q : ℚ))).toAffine.Point ∧
      Module.finrank ℤ (Curve (-(2 * p * q : ℚ))).toAffine.Point ≤ 3 := by
  classical
  have h : Cases p q := ⟨hp8, by omega⟩
  have ⟨hp2, hq2⟩ := cases_ne_two h
  have hpq : p ≠ q := by omega
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hDpos : (0 : ℚ) < 2 * p * q := by positivity
  have hBneg : (-(2 * p * q : ℚ)) < 0 := neg_neg_of_pos hDpos
  have hB : (-(2 * p * q : ℚ)) ≠ 0 := hBneg.ne
  have hBn : ¬IsSquare (-(2 * p * q : ℚ)) := not_isSquare_of_neg hBneg
  have hpn : ¬IsSquare (p : ℚ) := by
    simpa using not_isSquare_prime_mul hp (n := 1) hp.not_dvd_one
  have hqn : ¬IsSquare (q : ℚ) := by
    simpa using not_isSquare_prime_mul hq (n := 1) hq.not_dvd_one
  have h2qn : ¬IsSquare (q * 2 : ℚ) := by
    have := not_isSquare_prime_mul hq (n := 2)
      (fun h2 ↦ hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
    simpa using this
  have hqpQ : (q : ℚ) = 2 * p + 9 := by exact_mod_cast hqp
  have hmQ : (m : ℚ) ^ 2 = p + 8 * q := by exact_mod_cast hm
  let W := (Curve (-(2 * p * q : ℚ))).toAffine
  change 2 ≤ Module.finrank ℤ W.Point ∧ Module.finrank ℤ W.Point ≤ 3
  let T : W.Point := torsionPoint hB
  obtain ⟨hfin, hcard'⟩ := descentMap_bound hp hq hp2 hq2 hB
  have hcard := hcard'.trans (Nat.mul_le_mul_left 2 (originalReps_length h))
  obtain ⟨hfin', hrel'⟩ := relIndex_bound hp hq hp2 hq2 hB hBn
  have hrel_le := hrel'.trans (dualReps_length h)
  -- A point of the kernel of `α` outside `2E(ℚ)`.
  have hm0 : (m : ℚ) ≠ 0 := by
    intro h0
    rw [h0] at hmQ
    have : (0 : ℚ) < p + 8 * q := by positivity
    linarith
  obtain ⟨s₀, hs₀e⟩ : ∃ s₀ : ℚ, s₀ = m / 2 := ⟨_, rfl⟩
  have hs₀ : s₀ ≠ 0 := by rw [hs₀e]; exact div_ne_zero hm0 two_ne_zero
  have hs₀sq : 4 * s₀ ^ 2 = p + 8 * q := by rw [hs₀e, ← hmQ]; ring
  have hQc : OnCurve (-(2 * p * q : ℚ)) (s₀ ^ 2) (s₀ * (p - 8 * q) / 4) := by
    unfold OnCurve
    linear_combination (-s₀ ^ 2 * ((p + 8 * q) / 4 + s₀ ^ 2) / 4) * hs₀sq
  let Qp : W.Point := .some _ _ (nonsingular_of_onCurve hB hQc)
  have hxdQ : xd s₀ (s₀ * (p - 8 * q) / 4) = p := by
    have : s₀ * (p - 8 * q) / 4 / s₀ = (p - 8 * q) / 4 := by field_simp
    unfold xd
    rw [this]
    linear_combination hs₀sq / 2
  have hQK : Qp ∈ (descentMap hB).ker := by
    change pointClass Qp = 1
    change (if s₀ ^ 2 = 0 then _ else squareClass (s₀ ^ 2)) = 1
    rw [ite_eq_right (pow_ne_zero 2 hs₀)]
    exact (squareClass_eq_one (pow_ne_zero 2 hs₀)).mpr ⟨s₀, sq s₀⟩
  have hp0' : (p : ℚ) ≠ 0 := hp0.ne'
  have hpD : squareClass (p : ℚ) ≠ squareClass (2 * p * q : ℚ) := by
    refine squareClass_ne hp0' hDpos.ne' ?_
    rw [show (p : ℚ) * (2 * p * q) = q * 2 * p ^ 2 by ring]
    exact not_isSquare_mul_sq hp0' h2qn
  have hQn : Qp ∉ (nsmulAddMonoidHom 2).range := by
    intro hh
    have := class_of_double hp hq _ hs₀ rfl hh
    rw [hxdQ] at this
    rcases this with h1 | h1
    · exact hpn ((squareClass_eq_one hp0').mp h1)
    · exact hpD h1
  have hrel_ge : 2 ≤ (nsmulAddMonoidHom (α := W.Point) 2).range.relIndex (descentMap hB).ker := by
    have hne : (QuotientAddGroup.mk ⟨Qp, hQK⟩ : (descentMap hB).ker ⧸
        (nsmulAddMonoidHom (α := W.Point) 2).range.addSubgroupOf (descentMap hB).ker) ≠ 0 := by
      intro h0
      exact hQn (AddSubgroup.mem_addSubgroupOf.mp ((QuotientAddGroup.eq_zero_iff _).mp h0))
    have : Nontrivial ((descentMap hB).ker ⧸
        (nsmulAddMonoidHom (α := W.Point) 2).range.addSubgroupOf (descentMap hB).ker) :=
      ⟨⟨_, 0, hne⟩⟩
    change 1 < Nat.card ((descentMap hB).ker ⧸
      (nsmulAddMonoidHom (α := W.Point) 2).range.addSubgroupOf (descentMap hB).ker)
    exact Finite.one_lt_card
  -- Four points with distinct square classes.
  have hq0' : (q : ℚ) ≠ 0 := hq0.ne'
  have h2p : (-(2 * p) : ℚ) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hP₁ : OnCurve (-(2 * p * q : ℚ)) q (3 * q) := by
    unfold OnCurve
    linear_combination (-(q : ℚ) ^ 2) * hqpQ
  have hP₂ : OnCurve (-(2 * p * q : ℚ)) (-(2 * p)) (6 * p) := by
    unfold OnCurve
    linear_combination (-4 * (p : ℚ) ^ 2) * hqpQ
  let u : Fin 4 → W.Point := ![0, T, .some _ _ (nonsingular_of_onCurve hB hP₁),
    .some _ _ (nonsingular_of_onCurve hB hP₂)]
  let w : Fin 4 → SquareClasses := ![1, squareClass (-(2 * p * q : ℚ)), squareClass (q : ℚ),
    squareClass (-(2 * p) : ℚ)]
  have hαu : ∀ i, descentMap hB (u i) = Additive.ofMul (w i) := by
    intro i
    fin_cases i
    · rfl
    · exact congrArg Additive.ofMul (pointClass_torsion hB)
    · change Additive.ofMul (if (q : ℚ) = 0 then _ else squareClass (q : ℚ)) = _
      rw [ite_eq_right hq0']
      rfl
    · change Additive.ofMul (if (-(2 * p) : ℚ) = 0 then _ else squareClass (-(2 * p) : ℚ)) = _
      rw [ite_eq_right h2p]
      rfl
  have d₁ : (1 : SquareClasses) ≠ squareClass (-(2 * p * q : ℚ)) :=
    fun he ↦ hBn ((squareClass_eq_one hB).mp he.symm)
  have d₂ : (1 : SquareClasses) ≠ squareClass (q : ℚ) :=
    fun he ↦ hqn ((squareClass_eq_one hq0').mp he.symm)
  have d₃ : (1 : SquareClasses) ≠ squareClass (-(2 * p) : ℚ) :=
    fun he ↦ not_isSquare_of_neg (by linarith) ((squareClass_eq_one h2p).mp he.symm)
  have d₄ : squareClass (-(2 * p * q : ℚ)) ≠ squareClass (q : ℚ) :=
    squareClass_ne hB hq0' (not_isSquare_of_neg (by nlinarith))
  have d₅ : squareClass (-(2 * p * q : ℚ)) ≠ squareClass (-(2 * p) : ℚ) := by
    refine squareClass_ne hB h2p ?_
    rw [show (-(2 * p * q : ℚ)) * (-(2 * p)) = q * (2 * p) ^ 2 by ring]
    exact not_isSquare_mul_sq (by positivity) hqn
  have d₆ : squareClass (q : ℚ) ≠ squareClass (-(2 * p) : ℚ) :=
    squareClass_ne hq0' h2p (not_isSquare_of_neg (by nlinarith))
  have hw : Function.Injective w := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [w, d₁, d₂, d₃, d₄, d₅, d₆, d₁.symm, d₂.symm, d₃.symm, d₄.symm, d₅.symm,
        d₆.symm] at hij ⊢
  let v : Fin 4 → (descentMap hB).range := fun i ↦ ⟨descentMap hB (u i), u i, rfl⟩
  have hv : Function.Injective v := by
    intro i j hij
    apply hw
    have := congrArg Subtype.val hij
    change descentMap hB (u i) = descentMap hB (u j) at this
    rw [hαu, hαu] at this
    exact this
  have hcard4 : 4 ≤ Nat.card (descentMap hB).range := by
    simpa using Nat.card_le_card_of_injective v hv
  -- The index of `2E(ℚ)`.
  have hcq := rank_formula hp hq hpq hp2 hBneg
  have hrel : (nsmulAddMonoidHom (α := W.Point) 2).range.relIndex (descentMap hB).ker = 2 :=
    le_antisymm hrel_le hrel_ge
  rw [hrel] at hcq
  have hpw : 2 ^ Module.finrank ℤ W.Point = Nat.card (descentMap hB).range :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hcq.symm
  constructor
  · by_contra hlt
    have : 2 ^ Module.finrank ℤ W.Point ≤ 2 ^ 1 :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · by_contra hlt
    have : 2 ^ 4 ≤ 2 ^ Module.finrank ℤ W.Point :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

end MetaMathlibExt.finrank_point_two_mul_mul_eq_three

namespace MetaMathlibExt

@[expose] public section

/-- **Odd-rank curves y² = x³ − 2pqx: a rank three family.** Let $r$ be a positive integer such
that $p = 272r^2 + 120r + 9$ and $q = 2p + 9 = 544r^2 + 240r + 27$ are both prime, and let $E$
be the elliptic curve $y^2 = x^3 - 2pqx$ over $\mathbb{Q}$. If the rank of the group
$E(\mathbb{Q})$ of rational points is odd, then it equals $3$.

The odd-rank hypothesis stands for the parity conjecture for $E$.

Source: Renz Jimwel Mina and Jerico Bacani, *Rank of the Elliptic Curve y^2=x^3-2pqx*,
INTEGERS 26 (2026), Article A51, Theorem 2 (`integers-2026-A51-thm-2`). -/
public theorem finrank_point_two_mul_mul_eq_three {r : ℕ} (hr : 0 < r)
    (hp : (272 * r ^ 2 + 120 * r + 9).Prime) (hq : (544 * r ^ 2 + 240 * r + 27).Prime)
    (E : WeierstrassCurve ℚ)
    (hE : E = ⟨0, 0, 0,
      -(2 * (272 * r ^ 2 + 120 * r + 9 : ℕ) * (544 * r ^ 2 + 240 * r + 27 : ℕ) : ℚ), 0⟩)
    (hparity : Odd (Module.finrank ℤ E.toProjective.Point)) :
    Module.finrank ℤ E.toProjective.Point = 3
    := by
  -- The hypothesis `0 < r` is not needed: for `r = 0` the number `p = 9` is not prime.
  have _ := hr
  subst E
  have erank := (WeierstrassCurve.Projective.Point.toAffineAddEquiv
    (finrank_point_two_mul_mul_eq_three.Curve (-(2 * ((272 * r ^ 2 + 120 * r + 9 : ℕ) : ℚ) *
      ((544 * r ^ 2 + 240 * r + 27 : ℕ) : ℚ)))).toProjective).toIntLinearEquiv.finrank_eq
  rw [erank] at hparity ⊢
  have h8 : ∀ a : ℕ, (8 * a + 1) % 8 = 1 := fun a ↦ by omega
  obtain ⟨hlo, hhi⟩ := finrank_point_two_mul_mul_eq_three.main_bounds (m := 68 * r + 15) hp hq
    (by rw [show 272 * r ^ 2 + 120 * r + 9 = 8 * (34 * r ^ 2 + 15 * r + 1) + 1 by ring]
        exact h8 _)
    (by ring) (by ring)
  suffices ∀ n : ℕ, 2 ≤ n → n ≤ 3 → Odd n → n = 3 from this _ hlo hhi hparity
  rintro n h2 h3 ⟨k, hk⟩
  omega

/-- **Odd-rank curves y² = x³ − 2pqx: rank one, three or five case.** Let $p \ne q$ be primes
with $p \equiv q \equiv 1 \pmod 8$ and Legendre symbol $\left(\frac{p}{q}\right) = 1$, and let
$E$ be the elliptic curve $y^2 = x^3 - 2pqx$ over $\mathbb{Q}$. If the rank of the group
$E(\mathbb{Q})$ of rational points is odd, then it equals $1$, $3$ or $5$.

The odd-rank hypothesis stands for the parity conjecture for $E$.

Source: Renz Jimwel Mina and Jerico Bacani, *Rank of the Elliptic Curve y^2=x^3-2pqx*,
INTEGERS 26 (2026), Article A51, Theorem 1 (iii) (`integers-2026-A51-thm-1`). -/
public theorem finrank_point_two_mul_mul_eq_one_or_three_or_five {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (E : WeierstrassCurve ℚ)
    (hE : E = ⟨0, 0, 0, -(2 * p * q : ℚ), 0⟩)
    (hcase : p % 8 = 1 ∧ q % 8 = 1 ∧ jacobiSym p q = 1)
    (hparity : Odd (Module.finrank ℤ E.toProjective.Point)) :
    Module.finrank ℤ E.toProjective.Point = 1 ∨ Module.finrank ℤ E.toProjective.Point = 3 ∨
      Module.finrank ℤ E.toProjective.Point = 5 := by
  subst E
  let W := finrank_point_two_mul_mul_eq_three.Curve (-(2 * p * q : ℚ))
  have erank := (WeierstrassCurve.Projective.Point.toAffineAddEquiv
    W.toProjective).toIntLinearEquiv.finrank_eq
  rw [erank] at hparity ⊢
  -- The uniform bound only needs the two residue conditions to exclude the prime 2.
  obtain ⟨hp8, hq8, -⟩ := hcase
  have hle := finrank_point_two_mul_mul_eq_three.rank_le_five hp hq hpq (by omega) (by omega)
  suffices ∀ n : ℕ, n ≤ 5 → Odd n → n = 1 ∨ n = 3 ∨ n = 5 from this _ hle hparity
  rintro n hn ⟨k, hk⟩
  omega

end

end MetaMathlibExt
