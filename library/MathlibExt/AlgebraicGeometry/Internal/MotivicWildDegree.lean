/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicCompare
public import MathlibExt.AlgebraicGeometry.Internal.MotivicTangent

/-!
# Poles of a rational solution of a differential equation in characteristic five

For an injective evaluation `j`, assume `Scaled D j d` with `d ≠ 0` of degree at most `2n+1`. Let
`2 ≠ 0` and suppose the coefficient field has two distinct nontrivial cube roots of unity. For a
reduced solution `g = j p / j q` of `2 A(g) D g = j (C l) S(g)` with `q ≠ 0`, `l ≠ 0` and
`q³ ≠ p³`, factoring `q³-p³` bounds both degrees by `n`. The coefficients need not be constants of
`D`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

namespace Wild

open Polynomial

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k L]

/-- The polynomial used for the twist in characteristic five. -/
def S (x : L) := x ^ 4 + x

/-- The formal derivative of `S` in characteristic five. -/
def A (x : L) := 1 - x ^ 3

/-- Stability of the polynomial ring under a derivation multiplied by a denominator. -/
def Scaled (D : Derivation k L L) (j : K[X] →+* L) (d : K[X]) : Prop :=
  ∀ p : K[X], ∃ r : K[X], j d * D (j p) = j r

/-- If `D` preserves the image of the coefficients under `j` and `j d * D (j X)` lies in
the image of `j`, then `j d * D (j p)` lies there for every polynomial `p`. -/
theorem scaled_of_generators (D : Derivation k L L) (j : K[X] →+* L) (d : K[X])
    (hC : ∀ a : K, ∃ b : K, D (j (C a)) = j (C b))
    (hX : ∃ r : K[X], j d * D (j X) = j r) : Scaled D j d := by
  have hmul (p q : K[X]) (hp : ∃ r, j d * D (j p) = j r)
      (hq : ∃ r, j d * D (j q) = j r) : ∃ r, j d * D (j (p * q)) = j r := by
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    refine ⟨p * s + q * r, ?_⟩
    rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ← hr, ← hs]
    ring
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    exact ⟨r + s, by rw [map_add, map_add, mul_add, hr, hs, map_add]⟩
  | monomial n c =>
    obtain ⟨b, hb⟩ := hC c
    rw [← C_mul_X_pow_eq_monomial]
    apply hmul _ _ ⟨d * C b, by rw [hb, map_mul]⟩
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hX

private theorem clear_fraction (D : Derivation k L L) {x y a l : L} (hy : y ≠ 0)
    (he : 2 * A (x / y) * D (x / y) = l * S (x / y)) :
    (y ^ 3 - x ^ 3) * (2 * (y * (a * D x) - x * (a * D y))) =
      (l * (y * x * (x ^ 3 + y ^ 3))) * a := by
  calc
    _ = a * y ^ 5 * (2 * A (x / y) * D (x / y)) := by
      rw [A, D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp
    _ = _ := by
      rw [he, S]
      field_simp

/-- Clearing the denominators of the differential equation before cancelling common factors. -/
theorem raw_dvd {D : Derivation k L L} {j : K[X] →+* L} (hj : Function.Injective j)
    {d : K[X]} (hd : Scaled D j d) {p q : K[X]} (hq : q ≠ 0) {l : K}
    (he : 2 * A (j p / j q) * D (j p / j q) = j (C l) * S (j p / j q)) :
    q ^ 3 - p ^ 3 ∣ (C l * (q * p * (p ^ 3 + q ^ 3))) * d := by
  obtain ⟨r, hr⟩ := hd p
  obtain ⟨s, hs⟩ := hd q
  refine ⟨2 * (q * r - p * s), ?_⟩
  apply hj
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, ← hr, ← hs]
  exact (clear_fraction D ((map_ne_zero_iff j hj).mpr hq) he).symm

private theorem coprime_cubes {p q : K[X]} (hpq : IsCoprime p q) (h₂ : (2 : K) ≠ 0)
    (hne : q ^ 3 - p ^ 3 ≠ 0) : IsRelPrime (q ^ 3 - p ^ 3) (q * p * (p ^ 3 + q ^ 3)) := by
  intro r hr h
  by_contra hru
  obtain ⟨u, hu, hur⟩ := WfDvdMonoid.exists_irreducible_factor hru (ne_zero_of_dvd_ne_zero hne hr)
  have hu' := hu.prime
  have hd := hur.trans hr
  have noP (hdp : u ∣ p) : False := by
    have h₃ : u ∣ p ^ 3 := by rw [pow_succ]; exact dvd_mul_of_dvd_right hdp _
    have hq : u ∣ q ^ 3 := by
      simpa only [sub_add_cancel] using dvd_add hd h₃
    exact hu.not_isUnit (hpq.isUnit_of_dvd' hdp (hu'.dvd_of_dvd_pow hq))
  have noQ (hdq : u ∣ q) : False := by
    have h₃ : u ∣ q ^ 3 := by rw [pow_succ]; exact dvd_mul_of_dvd_right hdq _
    have hp : u ∣ p ^ 3 := by
      simpa only [sub_sub_cancel] using dvd_sub h₃ hd
    exact noP (hu'.dvd_of_dvd_pow hp)
  rcases hu'.dvd_or_dvd (hur.trans h) with h₁ | h₁
  · exact (hu'.dvd_or_dvd h₁).elim noQ noP
  have hq : u ∣ C (2 : K) * q ^ 3 := by
    rw [map_ofNat, show (2 : K[X]) * q ^ 3 = p ^ 3 + q ^ 3 + (q ^ 3 - p ^ 3) by ring]
    exact dvd_add h₁ hd
  have hunit : IsUnit (C (2 : K)) := (isUnit_iff_ne_zero.mpr h₂).map C
  exact noQ (hu'.dvd_of_dvd_pow (hunit.dvd_mul_left.mp hq))

private theorem factor_cubes {b c : K} (hs : b + c = -1) (hp : b * c = 1) (p q : K[X]) :
    q ^ 3 - p ^ 3 = (q - C 1 * p) * (q - C b * p) * (q - C c * p) := by
  have hs' : C b + C c = -(1 : K[X]) := by rw [← map_add, hs, map_neg, map_one]
  have hp' : C b * C c = (1 : K[X]) := by rw [← map_mul, hp, map_one]
  have h : (q - C b * p) * (q - C c * p) = q ^ 2 + q * p + p ^ 2 := by
    calc
      _ = q ^ 2 - (C b + C c) * q * p + (C b * C c) * p ^ 2 := by ring
      _ = _ := by rw [hs', hp']; ring
  rw [mul_assoc, h, map_one]
  ring

private theorem two_factors {p q : K[X]} {n : ℕ} {b c : K} (hne : b ≠ c)
    (hb : (q - C b * p).natDegree ≤ n) (hc : (q - C c * p).natDegree ≤ n) :
    p.natDegree ≤ n ∧ q.natDegree ≤ n := by
  have hp : p.natDegree ≤ n := by
    have h := (natDegree_sub_le _ _).trans (max_le hb hc)
    rw [show q - C b * p - (q - C c * p) = C (c-b) * p by rw [map_sub]; ring,
      natDegree_C_mul (sub_ne_zero.mpr hne.symm)] at h
    exact h
  refine ⟨hp, ?_⟩
  have h := (natDegree_add_le _ _).trans (max_le hb ((natDegree_C_mul_le b p).trans hp))
  rwa [sub_add_cancel] at h

/-- Two of the three linear combinations have small degree, hence so do the numerator and
 denominator. The input scalars are the two nontrivial cube roots of unity. -/
private theorem degree_bound {p q d : K[X]} {n : ℕ} (hd : d ≠ 0) (hdeg : d.natDegree ≤ 2 * n + 1)
    (hdiv : q ^ 3 - p ^ 3 ∣ d) {b c : K} (hs : b + c = -1) (hp : b * c = 1)
    (hb : 1 ≠ b) (hc : 1 ≠ c) (hbc : b ≠ c) : p.natDegree ≤ n ∧ q.natDegree ≤ n := by
  rw [factor_cubes hs hp] at hdiv
  have hn := ne_zero_of_dvd_ne_zero hd hdiv
  have hn' := left_ne_zero_of_mul hn
  have h := (natDegree_le_of_dvd hdiv hd).trans hdeg
  rw [natDegree_mul hn' (right_ne_zero_of_mul hn),
    natDegree_mul (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')] at h
  by_cases h₁ : (q - C 1 * p).natDegree ≤ n
  · by_cases h₂ : (q - C b * p).natDegree ≤ n
    · exact two_factors hb h₁ h₂
    · exact two_factors hc h₁ (by omega)
  · exact two_factors hbc (by omega) (by omega)

/-- In a variable with no poles of the coefficient derivation take `d=1`, `n=0`. For the
 distinguished variable take `d=1-X³`, `n=1`. -/
theorem degree_of_solution {D : Derivation k L L} {j : K[X] →+* L} (hj : Function.Injective j)
    {d : K[X]} (hd : Scaled D j d) (hd₀ : d ≠ 0) {n : ℕ} (hdeg : d.natDegree ≤ 2 * n + 1)
    {p q : K[X]} (hpq : IsCoprime p q) (hq : q ≠ 0) {l : K} (hl : l ≠ 0)
    (h₂ : (2 : K) ≠ 0) (hne : q ^ 3 - p ^ 3 ≠ 0)
    (he : 2 * A (j p / j q) * D (j p / j q) = j (C l) * S (j p / j q))
    {b c : K} (hs : b + c = -1) (hp : b * c = 1) (hb : 1 ≠ b) (hc : 1 ≠ c) (hbc : b ≠ c) :
    p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ q ^ 3 - p ^ 3 ∣ d := by
  have h := raw_dvd hj hd hq he
  rw [mul_assoc (C l), ((isUnit_iff_ne_zero.mpr hl).map C).dvd_mul_left] at h
  have hdiv := (coprime_cubes hpq h₂ hne).dvd_of_dvd_mul_left h
  obtain ⟨h₁, h₂⟩ := degree_bound hd₀ hdeg hdiv hs hp hb hc hbc
  exact ⟨h₁, h₂, hdiv⟩

end Wild

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
