/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.PowerOrdering
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Removing one prime from a common denominator

Take a positive cutoff `T`, a sparse set `R` of reserved odd primes and a
tag `B` of reserved primes at most `T`. At a power `q > T` of an unreserved
prime `p`, suppose `denom R T q` clears the sum with a natural numerator.
Use the common denominator `p · denom R T (q-1)`. Its quotient by
`q · label B` is nonzero modulo `p`. Under `Supply σ T` a subset of the
allowed reciprocals cancels the cleared numerator modulo `p`.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.DisjointUnitSums

open Finset

variable {R B A : Finset ℕ} {T j q p d D E : ℕ} {σ : ℝ} {s : ℚ}

/-- The rational sum of the reciprocals of the elements of `A`, with `1/0 = 0`. -/
def mass (A : Finset ℕ) : ℚ := ∑ n ∈ A, (1 : ℚ) / n

/-- Multiplying the rational number `s` by the natural number `D` gives a nonnegative integer. -/
def Clears (D : ℕ) (s : ℚ) := ∃ u : ℕ, D * s = (u : ℚ)

private theorem Clears.of_dvd (h : Clears D s) (hd : D ∣ E) : Clears E s := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨k, rfl⟩ := hd
  refine ⟨u * k, ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, mul_right_comm, hu]

/-- If `D > 0` and every element of `A` divides `D`, then `D` times the rational reciprocal sum of
`A` is the sum of the natural quotients `D / n` over `n ∈ A`, cast to the rationals. -/
theorem clear_sum (hd : 0 < D) (ha : ∀ n ∈ A, n ∣ D) :
    D * mass A = ((∑ n ∈ A, D / n : ℕ) : ℚ) := by
  rw [mass, mul_sum, Nat.cast_sum]
  refine sum_congr rfl fun n hn => ?_
  have h := Nat.pos_of_dvd_of_pos (ha n hn) hd
  rw [← mul_div_assoc, mul_one, div_eq_iff (by positivity)]
  exact_mod_cast (Nat.div_mul_cancel (ha n hn)).symm

/-- The denominator `n` has the form `q * label B * d`, where `q` is a positive power of a prime
`p`, no element of `R` divides `q`, and `d` satisfies `Factor R σ T p d`. -/
def Correction (R : Finset ℕ) (σ : ℝ) (T : ℕ) (B : Finset ℕ) (q n : ℕ) : Prop :=
  ∃ p a d : ℕ, p.Prime ∧ q = p ^ (a + 1) ∧ Free R q ∧ Factor R σ T p d ∧
    n = q * label B * d

/-- If `R` consists of odd primes, `B ⊆ R` has all its elements at most `T`, and `q ≥ T`, then
every correction denominator for `R, σ, T, B` at `q` divides `denom R T q`. -/
theorem Correction.dvd {n : ℕ} (h : Correction R σ T B q n) (hR : OddPrimes R)
    (hb : Tag R T B) (hq : T ≤ q) : n ∣ denom R T q := by
  obtain ⟨_, _, _, hp, he, hf, hd, rfl⟩ := h
  exact correction_dvd hR hb hq hp he hf hd

/-- If a correction denominator at `q` for `R, σ, T, B` divides `denom R T j` for some `j > 0`,
then `q ≤ j`. -/
theorem Correction.le {n : ℕ} (h : Correction R σ T B q n) (hj : 0 < j)
    (hd : n ∣ denom R T j) : q ≤ j := by
  obtain ⟨p, a, d, hp, rfl, _, _, rfl⟩ := h
  exact power_le_of_dvd hj hp ((dvd_mul_of_dvd_left (dvd_mul_right _ _) d).trans hd)

private theorem quotient_cast [Fact p.Prime] (hn : q * d ∣ D) (hd : p.Coprime d) :
    (↑(D / (q * d)) : ZMod p) = ↑(D / q) * (d : ZMod p)⁻¹ := by
  have hp := (Fact.out : p.Prime)
  have h : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
    (hp.coprime_iff_not_dvd.mp hd)
  apply mul_right_cancel₀ h
  rw [mul_assoc, inv_mul_cancel₀ h, mul_one, ← Nat.cast_mul, ← Nat.div_div_eq_div_mul,
    Nat.div_mul_cancel ((Nat.dvd_div_iff_mul_dvd ((dvd_mul_right _ _).trans hn)).mpr hn)]

private theorem decrease [Fact p.Prime] (hu : (p * D : ℕ) * s = (q : ℚ))
    (ha : ∀ n ∈ A, n ∣ p * D) (hD : 0 < D)
    (he : (∑ n ∈ A, (↑(p * D / n) : ZMod p)) = -(q : ZMod p)) :
    Clears D (s + mass A) := by
  have hp := (Fact.out : p.Prime).pos
  have hd : p ∣ q + ∑ n ∈ A, p * D / n := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sum, he, add_neg_cancel]
  obtain ⟨w, hw⟩ := hd
  refine ⟨w, ?_⟩
  apply mul_left_cancel₀ (by positivity : (p : ℚ) ≠ 0)
  rw [← mul_assoc, ← Nat.cast_mul, mul_add, hu, clear_sum (Nat.mul_pos hp hD) ha,
    ← Nat.cast_add, hw, Nat.cast_mul]

private theorem correct_stage (hR : OddPrimes R) (hs : Sparse R) (hb : Tag R T B)
    (hc : Supply σ T) (hT : 0 < T) (hj : T ≤ j) (h : Stage R (j + 1))
    (hu : Clears (denom R T (j + 1)) s) :
    ∃ A : Finset ℕ, (∀ n ∈ A, Correction R σ T B (j + 1) n) ∧
      Clears (denom R T j) (s + mass A) := by
  obtain ⟨p, a, hp, he, hf⟩ := h
  have inst : Fact p.Prime := ⟨hp⟩
  let D := denom R T j
  let b := (j + 1) * label B
  have hlabel := Nat.pos_of_dvd_of_pos (hb.dvd hR hj) (denom_pos R T j)
  have hb₀ : 0 < b := Nat.mul_pos (Nat.succ_pos _) hlabel
  have hstep := stage_step hj hp he hf
  obtain ⟨u, hnum⟩ := hu.of_dvd hstep
  have hq : j + 1 ∣ denom R T (j + 1) := dvd_denom (by omega) le_rfl (Or.inr hf)
  have hdiv : b ∣ p * D := ((hb.coprime hR hf).symm.mul_dvd_of_dvd_of_dvd hq
    (hb.dvd hR (by omega))).trans hstep
  let c : ZMod p := ↑(p * D / b)
  have hc₀ : c ≠ 0 := by
    intro hzero
    have hd := (Nat.dvd_div_iff_mul_dvd hdiv).mp ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
    rw [mul_comm b] at hd
    have h' : j + 1 ∣ D := (dvd_mul_right _ _).trans (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
    rw [he] at h'
    exact (Nat.not_succ_le_self j) (he.le.trans (power_le_of_dvd (hT.trans_le hj) hp h'))
  obtain ⟨S, hS, hsum⟩ := hc R hR hs p (-(u : ZMod p) / c)
  let A := S.image (b * ·)
  have hA (n) (hn : n ∈ A) : Correction R σ T B (j + 1) n := by
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hn
    exact ⟨p, a, d, hp, he, hf, hS d hd, rfl⟩
  have ha (n) (hn : n ∈ A) := ((hA n hn).dvd hR hb (by omega)).trans hstep
  refine ⟨A, hA, decrease hnum ha (denom_pos _ _ _) ?_⟩
  rw [show -(u : ZMod p) = c * ∑ d ∈ S, (d : ZMod p)⁻¹ by
    rw [hsum, mul_div_cancel₀ _ hc₀], mul_sum]
  unfold A
  rw [sum_image (mul_right_injective₀ hb₀.ne').injOn]
  exact sum_congr rfl fun d hd =>
    quotient_cast (ha _ (mem_image_of_mem _ hd)) ((hS d hd).coprime hp)

/-- Every element of `A` is a correction denominator for `R, σ, T, B` at some
stage `q` in `(T, Y]`. -/
def Repairs (R : Finset ℕ) (σ : ℝ) (T Y : ℕ) (B A : Finset ℕ) : Prop :=
  ∀ n ∈ A, ∃ q ∈ Ioc T Y, Correction R σ T B q n

/-- Let `0 < T ≤ Y`. Suppose `R` is a sparse set of odd primes, `B ⊆ R`
consists of primes at most `T`, and `Supply σ T` holds. For any rational number with
nonnegative integer numerator over `denom R T Y`, one can add a possibly empty
sum of distinct reciprocals from the correction stages in `(T,Y]` so that
`T!` clears the result. -/
theorem descent {Y : ℕ} (hR : OddPrimes R) (hs : Sparse R) (hb : Tag R T B)
    (hc : Supply σ T) (hT : 0 < T) (hy : T ≤ Y) (hu : Clears (denom R T Y) s) :
    ∃ A : Finset ℕ, Repairs R σ T Y B A ∧ Clears T.factorial (s + mass A) := by
  let P (j : ℕ) := ∃ A : Finset ℕ, (∀ n ∈ A, ∃ q ∈ Ioc j Y, Correction R σ T B q n) ∧
    Clears (denom R T j) (s + mass A)
  have base : P Y := ⟨∅, by simp, by simpa [mass]⟩
  have step (j : ℕ) (hj : j < Y) (hj' : T ≤ j) (ih : P (j + 1)) : P j := by
    obtain ⟨A, ha, hu⟩ := ih
    have ha' (n) (hn : n ∈ A) : ∃ q ∈ Ioc j Y, Correction R σ T B q n := by
      obtain ⟨q, hq, e⟩ := ha n hn
      exact ⟨q, Ioc_subset_Ioc_left (Nat.le_succ _) hq, e⟩
    by_cases h : Stage R (j + 1)
    · obtain ⟨U, hU, hw⟩ := correct_stage hR hs hb hc hT hj' h hu
      have hd : Disjoint A U := by
        refine disjoint_left.mpr fun n hn hn' => ?_
        obtain ⟨q, hq, e⟩ := ha n hn
        exact (mem_Ioc.mp hq).1.not_ge (e.le (Nat.succ_pos _) ((hU n hn').dvd hR hb (by omega)))
      refine ⟨A ∪ U, ?_, ?_⟩
      · intro n hn
        exact (mem_union.mp hn).elim (ha' n) fun e =>
          ⟨j + 1, mem_Ioc.mpr ⟨Nat.lt_succ_self _, hj⟩, hU n e⟩
      · simpa only [mass, sum_union hd, add_assoc] using hw
    exact ⟨A, ha', hu.of_dvd (no_stage hj' h)⟩
  obtain ⟨A, ha, hw⟩ := Nat.decreasingInduction' (motive := P) step hy base
  exact ⟨A, ha, hw.of_dvd ((denom_dvd R T T).trans (Nat.lcmUpto_dvd_factorial T))⟩

end MathlibExt.NumberTheory.DisjointUnitSums
