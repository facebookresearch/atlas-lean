/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.PairBound
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Monomial multiplicities and lower bounds for Gram determinants of Veronese vectors
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open Finset

variable {d n : ℕ}

/-- Multinomial coefficient of a monomial. -/
def mult (m : Mon d n) : ℕ := Nat.multinomial Finset.univ fun i => m.1 i

/-- The multinomial coefficient of a degree-`d` monomial is at most `d!`. -/
lemma mult_le (m : Mon d n) : mult m ≤ Nat.factorial d := by
  have h := Nat.multinomial_spec (Finset.univ : Finset (Fin (n + 1))) (fun i => m.1 i)
  have hs : ∑ i, m.1 i = d := by rw [← Finsupp.degree_eq_sum]; exact m.2
  rw [hs] at h
  have hpos : 0 < ∏ i, Nat.factorial (m.1 i) := Finset.prod_pos fun i _ => Nat.factorial_pos _
  calc mult m ≤ (∏ i, Nat.factorial (m.1 i)) * mult m := Nat.le_mul_of_pos_left _ hpos
    _ = Nat.factorial d := h

/-- The multinomial coefficient of a monomial is positive. -/
lemma mult_pos (m : Mon d n) : 0 < mult m := Nat.multinomial_pos _ _

/-- The multinomial theorem over the monomials of degree `d`. -/
lemma sum_mult (u : Fin (n + 1) → ℝ) :
    ∑ m : Mon d n, (mult m : ℝ) * ∏ i, u i ^ (m.1 i) = (∑ i, u i) ^ d := by
  classical
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_bij' (fun m _ => fun i => m.1 i)
    (fun k hk => ⟨Finsupp.equivFunOnFinite.symm k, by
      have := (Finset.mem_piAntidiag.mp hk).1
      rw [Finsupp.degree_eq_sum]; simpa using this⟩) ?_ ?_ ?_ ?_ ?_
  · intro m _
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun i _ => Finset.mem_univ i⟩
    rw [← Finsupp.degree_eq_sum]; exact m.2
  · intro k _; exact Finset.mem_univ _
  · intro m _; apply Subtype.ext; simp
  · intro k _; funext i; simp
  · intro m _; simp [mult]

/-- Weighted Lagrange identity. -/
lemma lagrange {ι : Type*} [Fintype ι] (c a b : ι → ℝ) :
    (∑ i, c i * a i ^ 2) * (∑ i, c i * b i ^ 2) - (∑ i, c i * a i * b i) ^ 2 =
      (∑ i, ∑ j, c i * c j * (a i * b j - a j * b i) ^ 2) / 2 := by
  have e : ∑ i, ∑ j, c i * c j * (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i, c i * a i ^ 2) * (∑ i, c i * b i ^ 2)) - 2 * (∑ i, c i * a i * b i) ^ 2 := by
    have h1 : ∑ i, ∑ j, c i * c j * (a i * b j - a j * b i) ^ 2 =
        ∑ i, ∑ j, (c i * a i ^ 2 * (c j * b j ^ 2) + c j * a j ^ 2 * (c i * b i ^ 2) -
          2 * (c i * a i * b i) * (c j * a j * b j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
    rw [h1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, sq]
    ring
  rw [e]; ring

private lemma G2_toE (a b : Vec d n) : G2 (toE a) (toE b) =
    (∑ m, (a m : ℝ) ^ 2) * (∑ m, (b m : ℝ) ^ 2) - (∑ m, (a m : ℝ) * b m) ^ 2 := by
  simp only [G2, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    PiLp.inner_apply, toE_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  congr 2
  refine Finset.sum_congr rfl fun m _ => ?_; ring

private lemma pow_sub_pow_ge {α β : ℝ} (hβ : 0 ≤ β) (hαβ : β ≤ α) (k : ℕ) :
    α ^ k * (α - β) ≤ α ^ (k + 1) - β ^ (k + 1) := by
  have h : β ^ k ≤ α ^ k := pow_le_pow_left₀ hβ hαβ k
  have : α ^ (k + 1) - β ^ (k + 1) - α ^ k * (α - β) = β * (α ^ k - β ^ k) := by ring
  nlinarith [mul_nonneg hβ (sub_nonneg.mpr h)]

/-- For `d ≥ 1`, the Gram determinant of the monomial vectors multiplied by `(d!)²` is at least
`|x|^(2(d-1)) |y|^(2(d-1)) gram x y`. -/
theorem G2_nu_ge (hd : 1 ≤ d) (x y : Fin (n + 1) → ℤ) :
    (∑ i, (x i : ℝ) ^ 2) ^ (d - 1) * (∑ i, (y i : ℝ) ^ 2) ^ (d - 1) * gram x y ≤
      ((Nat.factorial d : ℕ) : ℝ) ^ 2 * G2 (toE (nu (d := d) x)) (toE (nu (d := d) y)) := by
  set a : Mon d n → ℝ := fun m => (nu x m : ℝ)
  set b : Mon d n → ℝ := fun m => (nu y m : ℝ)
  set c : Mon d n → ℝ := fun m => (mult m : ℝ)
  have hc0 : ∀ m, 0 ≤ c m := fun m => Nat.cast_nonneg _
  have hcl : ∀ m, c m ≤ (Nat.factorial d : ℝ) := fun m => by
    have := mult_le m; simp only [c]; exact_mod_cast this
  have ha2 : ∀ m : Mon d n, a m ^ 2 = ∏ i, ((x i : ℝ) ^ 2) ^ (m.1 i) := fun m => by
    simp only [a, nu]; push_cast; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => by ring
  have hb2 : ∀ m : Mon d n, b m ^ 2 = ∏ i, ((y i : ℝ) ^ 2) ^ (m.1 i) := fun m => by
    simp only [b, nu]; push_cast; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => by ring
  have hab : ∀ m : Mon d n, a m * b m = ∏ i, ((x i : ℝ) * y i) ^ (m.1 i) := fun m => by
    simp only [a, b, nu]; push_cast; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have sA : ∑ m, c m * a m ^ 2 = (∑ i, (x i : ℝ) ^ 2) ^ d := by
    rw [← sum_mult]; exact Finset.sum_congr rfl fun m _ => by rw [ha2]
  have sB : ∑ m, c m * b m ^ 2 = (∑ i, (y i : ℝ) ^ 2) ^ d := by
    rw [← sum_mult]; exact Finset.sum_congr rfl fun m _ => by rw [hb2]
  have sC : ∑ m, c m * a m * b m = (∑ i, (x i : ℝ) * y i) ^ d := by
    rw [← sum_mult]; exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc, hab]
  have hG : G2 (toE (nu (d := d) x)) (toE (nu (d := d) y)) =
      (∑ i, ∑ j, 1 * 1 * (a i * b j - a j * b i) ^ 2) / 2 := by
    rw [G2_toE, ← lagrange (fun _ => (1 : ℝ)) a b]; simp [a, b]
  have hW := lagrange c a b
  rw [sA, sB, sC] at hW
  have hWle : (∑ i, ∑ j, c i * c j * (a i * b j - a j * b i) ^ 2) / 2 ≤
      ((Nat.factorial d : ℕ) : ℝ) ^ 2 * ((∑ i, ∑ j, 1 * 1 * (a i * b j - a j * b i) ^ 2) / 2) := by
    simp only [one_mul]
    rw [mul_div_assoc', Finset.mul_sum]
    gcongr with i _
    rw [Finset.mul_sum]
    gcongr with j _
    calc c i * c j ≤ (Nat.factorial d : ℝ) * (Nat.factorial d : ℝ) :=
          mul_le_mul (hcl i) (hcl j) (hc0 j) (Nat.cast_nonneg _)
      _ = ((Nat.factorial d : ℕ) : ℝ) ^ 2 := by ring
  rw [hG]
  set P := ∑ i, (x i : ℝ) ^ 2
  set Q := ∑ i, (y i : ℝ) ^ 2
  set R := ∑ i, (x i : ℝ) * y i
  have hCS : R ^ 2 ≤ P * Q := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (x i : ℝ)) (fun i => (y i : ℝ))
    simpa [P, Q, R] using this
  have key := pow_sub_pow_ge (sq_nonneg R) hCS (d - 1)
  rw [Nat.sub_add_cancel hd] at key
  have hgram : gram x y = P * Q - R ^ 2 := rfl
  calc P ^ (d - 1) * Q ^ (d - 1) * gram x y = (P * Q) ^ (d - 1) * (P * Q - R ^ 2) := by
        rw [hgram, mul_pow]
    _ ≤ (P * Q) ^ d - (R ^ 2) ^ d := key
    _ = P ^ d * Q ^ d - (R ^ d) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 d]
    _ = (∑ i, ∑ j, c i * c j * (a i * b j - a j * b i) ^ 2) / 2 := hW
    _ ≤ _ := hWle

/-- The gcd of the two-by-two minors of two points. -/
noncomputable def pgcd (x y : Fin (n + 1) → ℤ) : ℤ :=
  (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).gcd fun p => x p.1 * y p.2 - x p.2 * y p.1

private lemma not_dvd_of_prim {x : Fin (n + 1) → ℤ} (hx : IsPrim n x) {p : ℕ} (hp : p.Prime) :
    ∃ i, ¬ (p : ℤ) ∣ x i := by
  by_contra h; push Not at h
  have := hx p h
  rw [Int.isUnit_iff] at this
  rcases this with h1 | h1
  · exact hp.one_lt.ne' (by exact_mod_cast h1)
  · have : (0 : ℤ) ≤ p := Nat.cast_nonneg p; omega

/-- For `d ≥ 1` and primitive `x,y`, the gcd of their monomial minors divides `pgcd x y`. -/
lemma vgcd_dvd_pgcd (hd : 1 ≤ d) {x y : Fin (n + 1) → ℤ} (hx : IsPrim n x) (hy : IsPrim n y) :
    vgcd (d := d) x y ∣ pgcd x y := by
  classical
  set V := vgcd (d := d) x y
  have hV : ∀ p, V ∣ vminor (d := d) x y p := fun p =>
    Finset.gcd_dvd (Finset.mem_univ p)
  -- step 1
  have h1 : ∀ k, V ∣ (x k * y k) ^ (d - 1) * pgcd x y := by
    intro k
    have : V ∣ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).gcd
        (fun p => (x k * y k) ^ (d - 1) * (x p.1 * y p.2 - x p.2 * y p.1)) := by
      refine Finset.dvd_gcd fun p _ => ?_
      have := hV (mixMon hd k p.1, mixMon hd k p.2)
      simp only [vminor, nu_mixMon] at this
      have e : x k ^ (d - 1) * x p.1 * (y k ^ (d - 1) * y p.2) -
          x k ^ (d - 1) * x p.2 * (y k ^ (d - 1) * y p.1) =
          (x k * y k) ^ (d - 1) * (x p.1 * y p.2 - x p.2 * y p.1) := by ring
      rwa [e] at this
    rw [Finset.gcd_mul_left] at this
    exact this.trans (mul_dvd_mul_right (normalize_dvd_iff.mpr dvd_rfl) _)
  -- step 2
  set G := (Finset.univ : Finset (Fin (n + 1))).gcd fun k => (x k * y k) ^ (d - 1)
  have h2 : V ∣ G * pgcd x y := by
    have : V ∣ (Finset.univ : Finset (Fin (n + 1))).gcd fun k => (x k * y k) ^ (d - 1) * pgcd x y :=
      Finset.dvd_gcd fun k _ => h1 k
    rw [Finset.gcd_mul_right] at this
    exact this.trans (mul_dvd_mul_left _ (normalize_dvd_iff.mpr dvd_rfl))
  -- step 3
  have h3 : IsCoprime V G := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpV : (p : ℤ) ∣ V := (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_left _ _)
    have hpG : (p : ℤ) ∣ G := (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_right _ _)
    have hd2 : 2 ≤ d := by
      by_contra h
      have hd1 : d = 1 := by omega
      subst hd1
      have hG1 : G ∣ 1 := by
        have := (Finset.gcd_dvd (Finset.mem_univ (0 : Fin (n + 1))) :
          G ∣ (x 0 * y 0) ^ (1 - 1))
        rw [Nat.sub_self, pow_zero] at this
        exact this
      have h1' : (p : ℤ) ∣ 1 := hpG.trans hG1
      have h1'' := Int.eq_one_of_dvd_one (Nat.cast_nonneg p) h1'
      exact hp.one_lt.ne' (by exact_mod_cast h1'')
    have hpk : ∀ k, (p : ℤ) ∣ x k * y k := by
      intro k
      have := hpG.trans (Finset.gcd_dvd (Finset.mem_univ k) : G ∣ (x k * y k) ^ (d - 1))
      exact Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.mp hp) this
    obtain ⟨k₁, hk₁⟩ := not_dvd_of_prim hx hp
    obtain ⟨k₂, hk₂⟩ := not_dvd_of_prim hy hp
    have hpi := Nat.prime_iff_prime_int.mp hp
    have hy₁ : (p : ℤ) ∣ y k₁ := (hpi.dvd_or_dvd (hpk k₁)).resolve_left hk₁
    have hx₂ : (p : ℤ) ∣ x k₂ := (hpi.dvd_or_dvd (hpk k₂)).resolve_right hk₂
    have hm := hpV.trans (hV (powMon k₁, powMon k₂))
    simp only [vminor, nu_powMon] at hm
    have h0 : (p : ℤ) ∣ x k₂ ^ d * y k₁ ^ d := Dvd.dvd.mul_right (dvd_pow hx₂ (by omega)) _
    have : (p : ℤ) ∣ x k₁ ^ d * y k₂ ^ d := by
      have := dvd_add hm h0; simpa using this
    rcases hpi.dvd_or_dvd this with h | h
    · exact hk₁ (hpi.dvd_of_dvd_pow h)
    · exact hk₂ (hpi.dvd_of_dvd_pow h)
  exact h3.dvd_of_dvd_mul_left h2

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
