/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.TernaryGenus.Local

/-!
# Clearing denominators at finitely many primes by a reflection

Let `T` be a positive definite symmetric integer matrix and let `x = X / D₀ ∈ ℚⁿ` be a rational
representation of `N`, that is `qform T X = D₀² N`. Suppose that for every prime `p` dividing a
fixed `m > 0`, the integer `N` is represented by `T` modulo every power of `p`. Then `N` also has
a rational representation `V / D` whose denominator `D` is prime to `m`
(`exists_rep_coprime_denom`).

The new representation is the second intersection point of the line through `x` and a suitable
integer vector `y` with the quadric `qform T = N`, that is the image of `x` under the reflection in
`x - y`. The vector `y` is chosen by the Chinese remainder theorem so that `qform T y ≡ N` modulo
a high power of each `p ∣ m`, with a sign change at each `p` that keeps the `p`-adic valuation of
`qform T (x - y)` bounded.

This is the argument of the proof of the Davenport–Cassels lemma, carried out at finitely many
primes with the integrality coming from local representations instead of from a Euclidean
property of the form.

## References

* J.-P. Serre, *A Course in Arithmetic*, Springer, 1973, Chapter IV, Appendix (the
  Davenport–Cassels lemma).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TernaryGenus

open Matrix

/-- Coordinatewise congruent vectors have congruent values. -/
theorem qform_sub_dvd {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) {a b : Fin n → ℤ} {c : ℤ}
    (h : ∀ i, c ∣ a i - b i) : c ∣ qform T a - qform T b := by
  have key : ∀ x y : Fin n → ℤ, qform T x - qform T y =
      ∑ i, ∑ j, T i j * ((x i - y i) * x j + y i * (x j - y j)) := by
    intro x y
    simp only [qform_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [key]
  exact Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ =>
    Dvd.dvd.mul_left (dvd_add ((h i).mul_right _) ((h j).mul_left _)) _

/-- A prime power `p ^ n` with `n ≥ 1` does not divide `n`. -/
theorem not_pow_dvd_self {p n : ℕ} (hp : p.Prime) (hn : 0 < n) : ¬ p ^ n ∣ n := fun h =>
  absurd (Nat.le_of_dvd hn h) (not_le.mpr (Nat.lt_pow_self hp.one_lt))

/-- The Chinese remainder theorem for integer vectors modulo the powers `p ^ M` of the primes `p`
dividing `m`. -/
theorem exists_crt_vec (m M : ℕ) (w : ℕ → Fin 3 → ℤ) :
    ∃ y : Fin 3 → ℤ, ∀ p ∈ m.primeFactors, ∀ j, (p : ℤ) ^ M ∣ y j - w p j := by
  have hco : Pairwise (Function.onFun IsCoprime
      (fun p : m.primeFactors => Ideal.span {((p : ℕ) : ℤ) ^ M})) := by
    intro p q hpq
    simp only [Function.onFun, Ideal.isCoprime_span_singleton_iff]
    have hp := Nat.prime_of_mem_primeFactors p.2
    have hq := Nat.prime_of_mem_primeFactors q.2
    have hne : (p : ℕ) ≠ q := fun h => hpq (Subtype.ext h)
    have : Nat.Coprime ((p : ℕ) ^ M) ((q : ℕ) ^ M) :=
      Nat.Coprime.pow M M ((Nat.coprime_primes hp hq).mpr hne)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  choose r hr using fun j : Fin 3 =>
    Ideal.exists_forall_sub_mem_ideal hco (fun p : m.primeFactors => w p j)
  refine ⟨r, fun p hp j => ?_⟩
  have := hr j ⟨p, hp⟩
  rwa [Ideal.mem_span_singleton] at this

/-- **Clearing denominators at the primes of `m`.** Let `T` be positive definite and symmetric and
let `N > 0` and `m ≠ 0`. If `qform T X = D₀² N` for some `X` and some `D₀ > 0`, and `N` is
represented by `T` modulo every power of every prime dividing `m`, then `qform T V = D² N` for
some `V` and some `D > 0` prime to `m`. -/
theorem exists_rep_coprime_denom {T : Matrix (Fin 3) (Fin 3) ℤ} (hT : T.IsSymm)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qform T x) {N : ℤ} (hN : 0 < N) {m : ℕ} (hm : m ≠ 0)
    (hloc : ∀ p : ℕ, p.Prime → p ∣ m → ∀ K : ℕ, ∃ z : Fin 3 → ℤ, (p : ℤ) ^ K ∣ qform T z - N)
    {X : Fin 3 → ℤ} {D₀ : ℕ} (hD₀ : 0 < D₀) (hX : qform T X = (D₀ : ℤ) ^ 2 * N) :
    ∃ (D : ℕ) (V : Fin 3 → ℤ), 0 < D ∧ D.Coprime m ∧ qform T V = (D : ℤ) ^ 2 * N := by
  classical
  set M : ℕ := (4 * (D₀ : ℤ) ^ 2 * N).natAbs with hM
  have hMpos : 0 < M := by
    rw [hM]; apply Int.natAbs_pos.mpr; positivity
  -- the value along the line through `X / D₀` and `y`
  set q : (Fin 3 → ℤ) → ℤ := fun y => qform T (X - (D₀ : ℤ) • y) with hq
  have hqsum : ∀ y, q y + q (-y) = 4 * (D₀ : ℤ) ^ 2 * N + 2 * (D₀ : ℤ) ^ 2 * (qform T y - N) := by
    intro y
    simp only [hq, sub_eq_add_neg, smul_neg, neg_neg]
    rw [qform_add hT, qform_add hT, QuadraticMap.map_neg, qform_smul, hX]
    simp only [mulVec_neg, mulVec_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    ring
  -- good local approximations, with a sign at each prime
  have hw : ∀ p : ℕ, ∃ w : Fin 3 → ℤ, p ∈ m.primeFactors →
      (p : ℤ) ^ M ∣ qform T w - N ∧ ¬ (p : ℤ) ^ M ∣ q w := by
    intro p
    by_cases hp : p ∈ m.primeFactors
    · have hpp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨z, hz⟩ := hloc p hpp (Nat.dvd_of_mem_primeFactors hp) M
      have hnot : ¬ (p : ℤ) ^ M ∣ 4 * (D₀ : ℤ) ^ 2 * N := by
        intro h
        have h' : p ^ M ∣ M := by
          rw [hM]; exact Int.natCast_dvd.mp (by exact_mod_cast h)
        exact not_pow_dvd_self hpp hMpos h'
      by_cases hzq : (p : ℤ) ^ M ∣ q z
      · refine ⟨-z, fun _ => ⟨by rwa [QuadraticMap.map_neg], fun h => hnot ?_⟩⟩
        have hs := hqsum z
        have : (p : ℤ) ^ M ∣ q z + q (-z) - 2 * (D₀ : ℤ) ^ 2 * (qform T z - N) :=
          dvd_sub (dvd_add hzq h) (hz.mul_left _)
        rw [hs] at this
        simpa using this
      · exact ⟨z, fun _ => ⟨hz, hzq⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose w hw using hw
  obtain ⟨y, hy⟩ := exists_crt_vec m M w
  have hyN : ∀ p ∈ m.primeFactors, (p : ℤ) ^ M ∣ qform T y - N := by
    intro p hp
    have h := qform_sub_dvd T (hy p hp)
    have := dvd_add h (hw p hp).1
    simpa using this
  have hyq : ∀ p ∈ m.primeFactors, ¬ (p : ℤ) ^ M ∣ q y := by
    intro p hp h
    apply (hw p hp).2
    have h2 : (p : ℤ) ^ M ∣ q y - q (w p) := by
      simp only [hq]
      apply qform_sub_dvd
      intro j
      have := (hy p hp j).mul_left (D₀ : ℤ)
      simpa [mul_sub] using this.neg_right
    have := dvd_sub h h2
    simpa using this
  -- the reflected point
  set W := X - (D₀ : ℤ) • y with hW
  by_cases hW0 : W = 0
  · refine ⟨1, y, one_pos, Nat.coprime_one_left m, ?_⟩
    have hXy : X = (D₀ : ℤ) • y := by rw [← sub_eq_zero]; exact hW0
    rw [hXy, qform_smul] at hX
    have hD : (D₀ : ℤ) ^ 2 ≠ 0 := by positivity
    simpa using mul_left_cancel₀ hD hX
  have hqW : 0 < q y := hpos W hW0
  set e := qform T y - N with he
  set Q := q y with hQ
  set b := y ⬝ᵥ (T *ᵥ W) with hb
  have hXexp : qform T X = (D₀ : ℤ) ^ 2 * qform T y + 2 * (D₀ : ℤ) * b + Q := by
    have : X = (D₀ : ℤ) • y + W := by rw [hW]; abel
    rw [this, qform_add hT, qform_smul, smul_dotProduct, smul_eq_mul]
    simp only [hQ, hq, hb, hW]
    ring
  set V' := Q • y + (e * D₀) • W with hV'
  have hV'Q : qform T V' = Q ^ 2 * N := by
    rw [hV', qform_add hT, qform_smul, qform_smul]
    simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [hXexp] at hX
    have hQW : qform T W = Q := rfl
    rw [hQW, ← hb]
    linear_combination (Q * e) * hX
  -- divide by `g = gcd (Q, e D₀)`
  set g : ℤ := (Int.gcd Q (e * D₀) : ℤ) with hg
  have hgpos : 0 < g := by
    rw [hg]; exact_mod_cast Int.gcd_pos_of_ne_zero_left _ hqW.ne'
  obtain ⟨Q₁, hQ₁⟩ : g ∣ Q := Int.gcd_dvd_left _ _
  obtain ⟨r₁, hr₁⟩ : g ∣ e * D₀ := Int.gcd_dvd_right _ _
  have hcop : IsCoprime Q₁ r₁ := by
    have h := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd (i := Q) (j := e * D₀)
      (Int.gcd_pos_of_ne_zero_left _ hqW.ne'))
    have hQd : Q / g = Q₁ := by rw [hQ₁]; exact Int.mul_ediv_cancel_left _ hgpos.ne'
    have hrd : e * D₀ / g = r₁ := by rw [hr₁]; exact Int.mul_ediv_cancel_left _ hgpos.ne'
    change IsCoprime (Q / g) (e * D₀ / g) at h
    rwa [hQd, hrd] at h
  have hQ₁pos : 0 < Q₁ := by
    rcases lt_trichotomy Q₁ 0 with h | h | h
    · nlinarith
    · rw [h, mul_zero] at hQ₁; omega
    · exact h
  refine ⟨Q₁.natAbs, Q₁ • y + r₁ • W, Int.natAbs_pos.mpr hQ₁pos.ne', ?_, ?_⟩
  · apply Nat.Coprime.symm
    apply Nat.coprime_of_dvd
    intro p hp hpm hpQ
    have hpmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩
    have hpQ' : (p : ℤ) ∣ Q₁ := Int.natCast_dvd.mpr hpQ
    have hpr : ¬ (p : ℤ) ∣ r₁ := fun h =>
      (Nat.prime_iff_prime_int.mp hp).not_isUnit (hcop.isUnit_of_dvd' hpQ' h)
    apply hyq p hpmem
    have h1 : (p : ℤ) ^ M ∣ g * r₁ := by
      rw [← hr₁]; exact (hyN p hpmem).mul_right _
    have hco : IsCoprime ((p : ℤ) ^ M) r₁ :=
      IsCoprime.pow_left ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hpr)
    have h2 : (p : ℤ) ^ M ∣ g := hco.dvd_of_dvd_mul_right h1
    rw [hQ₁]
    exact h2.mul_right _
  · have hVg : g • (Q₁ • y + r₁ • W) = V' := by
      rw [hV', smul_add, smul_smul, smul_smul, ← hQ₁, ← hr₁]
    have h := hV'Q
    rw [← hVg, qform_smul, hQ₁] at h
    have hg2 : g ^ 2 ≠ 0 := by positivity
    have : qform T (Q₁ • y + r₁ • W) = Q₁ ^ 2 * N := by
      apply mul_left_cancel₀ hg2
      linear_combination h
    rw [this, Int.natCast_natAbs, sq_abs]

end MathlibExt.NumberTheory.TernaryGenus
