/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.UniversalLinearDForm
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryFiveCarmichaelOfPrimeKTuples
import MathlibExt.NumberTheory.JacobiSymbolDiscriminant
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Two-prime-factor $D$-Carmichael numbers

For an integer $D$ and primes $p < q$ with $pq$ a $D$-Carmichael number, this module shows that
$(Dx + p)(Dx + q)$ is a universal $D$-form with signs $-1, 1$, that the products of its prime values
are primary $D$-Carmichael numbers, and that under the prime $k$-tuples conjecture there are
infinitely many of them. It also characterizes the $5$-Carmichael numbers with two prime factors
as the products $(10x + 7)(10x + 9)$ of twin primes.

## Implementation notes

The characterization of two-prime $D$-Carmichael numbers, `isDCarmichael_mul_iff`, and the
invariance of the signs $\left(\frac{D}{p}\right)$ under $p \mapsto p + Dx$,
`jacobiSym_prime_add_mul_eq`, carry over from $pq$ to the shifted products. Primality of the
shifted factors comes from the prime $k$-tuples hypothesis, applied to the forms $|D| x + p$ and
$|D| x + q$; no prime divides all values of $(Dx + p)(Dx + q)$, since a prime not dividing $D$ that
divided both factors at two of $x = 0, 1, 2$ would divide $1$ or $2$.

The base-$P$ digits of $P(P + 2)$ are $0, 2, 1$ and its base-$(P + 2)$ digits are $0, P$, which
gives the bounds on the extended digit sums.

The square $p^2$ of an odd prime $p = 2k + 1 \ne 5$ is not $5$-Carmichael: the parameters
$P = p$ and $Q = k^2 + k - 1$ have discriminant $5$, and modulo $P^2$ one has
$U_{2t} \equiv t (-Q)^{t-1} P$, so $p^2 \nmid U_{p^2 - 1}$ because $p \nmid (p^2 - 1)/2$.

## References

* Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
  Theorem 4 (not read; unverified).
-/

namespace MetaMathlibExt

@[expose] public section

/-! ### Squares of primes are not $5$-Carmichael -/

section Square

-- For a Lucas sequence whose trace is `P`, the terms modulo `P²`.
private theorem lucasU_two_mul_sub_dvd (s : LucasSequenceParams) (t : ℕ) :
    s.p ^ 2 ∣ lucasU s (2 * t) - t * (-s.q) ^ (t - 1) * s.p ∧
      s.p ^ 2 ∣ lucasU s (2 * t + 1) - (-s.q) ^ t := by
  induction t with
  | zero => simp [lucasU]
  | succ t ih =>
    obtain ⟨h0, h1⟩ := ih
    have hpow : (t : ℤ) * (-s.q) ^ (t - 1) * (-s.q) = t * (-s.q) ^ t := by
      rcases t with _ | t
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    have e2 : lucasU s (2 * (t + 1)) =
        s.p * lucasU s (2 * t + 1) - s.q * lucasU s (2 * t) := by
      rw [show 2 * (t + 1) = 2 * t + 2 by ring]
      rfl
    have h2 : s.p ^ 2 ∣
        lucasU s (2 * (t + 1)) - ((t + 1 : ℕ) : ℤ) * (-s.q) ^ (t + 1 - 1) * s.p := by
      rw [e2, Nat.add_sub_cancel]
      have : s.p * lucasU s (2 * t + 1) - s.q * lucasU s (2 * t) -
          ((t + 1 : ℕ) : ℤ) * (-s.q) ^ t * s.p =
          s.p * (lucasU s (2 * t + 1) - (-s.q) ^ t) -
            s.q * (lucasU s (2 * t) - t * (-s.q) ^ (t - 1) * s.p) := by
        push_cast
        linear_combination s.p * hpow
      rw [this]
      exact dvd_sub (h1.mul_left _) (h0.mul_left _)
    refine ⟨h2, ?_⟩
    have hP : s.p ∣ lucasU s (2 * (t + 1)) := by
      have := (dvd_pow_self s.p two_ne_zero).trans h2
      have hc : s.p ∣ ((t + 1 : ℕ) : ℤ) * (-s.q) ^ (t + 1 - 1) * s.p := dvd_mul_left _ _
      simpa using dvd_add this hc
    have e3 : lucasU s (2 * (t + 1) + 1) =
        s.p * lucasU s (2 * (t + 1)) - s.q * lucasU s (2 * t + 1) := by
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by ring, show 2 * (t + 1) = 2 * t + 1 + 1 by ring]
      rfl
    rw [e3]
    have : s.p * lucasU s (2 * (t + 1)) - s.q * lucasU s (2 * t + 1) - (-s.q) ^ (t + 1) =
        s.p * lucasU s (2 * (t + 1)) - s.q * (lucasU s (2 * t + 1) - (-s.q) ^ t) := by
      ring
    rw [this]
    exact dvd_sub (by rw [pow_two]; exact mul_dvd_mul_left _ hP) (h1.mul_left _)

-- The square of a prime is not `5`-Carmichael: for `p = 2k + 1` the parameters `P = p` and
-- `Q = k² + k - 1` have discriminant `5`, and `p²` does not divide `U_{p² - 1}`.
private theorem not_isDCarmichael_five_mul_self {p : ℕ} (hp : p.Prime) :
    ¬ IsDCarmichael 5 (p * p) := by
  rintro ⟨-, hodd, -, -, hcop, hall⟩
  have hpodd : Odd p := (Nat.odd_mul.mp hodd).1
  have hcop5 : IsCoprime (5 : ℤ) p := by
    rw [Nat.cast_mul, IsCoprime.mul_right_iff] at hcop
    exact hcop.1
  obtain ⟨u, v, huv⟩ := hcop5
  obtain ⟨k, hk⟩ := hpodd
  have hQ0 : (k : ℤ) ^ 2 + k - 1 ≠ 0 := by
    intro h
    have : (k : ℤ) * (k + 1) = 1 := by linear_combination h
    have h2 : Even ((k : ℤ) * (k + 1)) := Int.even_mul_succ_self _
    rw [this] at h2
    exact (by decide : ¬ Even (1 : ℤ)) h2
  let s : LucasSequenceParams := ⟨p, (k : ℤ) ^ 2 + k - 1, hQ0⟩
  have hpk : (p : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  have hdisc : s.p ^ 2 - 4 * s.q = 5 := by
    simp only [s, hpk]
    ring
  have hcopPQ : IsCoprime s.p s.q := ⟨u * s.p + v, -4 * u, by linear_combination u * hdisc + huv⟩
  have hsc : s.IsCoprime := hcopPQ
  have hQn : IsCoprime s.q ((p * p : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact hcopPQ.symm.mul_right hcopPQ.symm
  have hd := hall s hsc hdisc hQn
  have hp0 : p ≠ 0 := hp.ne_zero
  have hj : jacobiSym 5 (p * p) = 1 := by
    rw [jacobiSym.mul_right' 5 hp0 hp0]
    have hc : Int.gcd 5 p = 1 := Int.isCoprime_iff_gcd_eq_one.mp ⟨u, v, huv⟩
    rcases jacobiSym.eq_one_or_neg_one hc with h | h <;> rw [h] <;> norm_num
  set t := 2 * k ^ 2 + 2 * k with ht
  have hidx : ((p * p : ℕ) - jacobiSym 5 (p * p)).toNat = 2 * t := by
    rw [hj, Nat.cast_mul, hpk]
    have : (2 * (k : ℤ) + 1) * (2 * k + 1) - 1 = ((2 * t : ℕ) : ℤ) := by
      push_cast [ht]
      ring
    rw [this, Int.toNat_natCast]
  rw [hidx] at hd
  obtain ⟨h0, -⟩ := lucasU_two_mul_sub_dvd s t
  have hsp : s.p = p := rfl
  rw [hsp] at h0
  have hsq : ((p * p : ℕ) : ℤ) = (p : ℤ) ^ 2 := by push_cast; ring
  rw [hsq] at hd
  have h1 : (p : ℤ) ^ 2 ∣ t * (-s.q) ^ (t - 1) * p := by
    have := dvd_sub hd h0
    simpa using this
  have h2 : (p : ℤ) ∣ t * (-s.q) ^ (t - 1) := by
    rw [pow_two] at h1
    exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hp0) h1
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpz.dvd_or_dvd h2 with h3 | h3
  · -- `p ∣ t` would give `p ∣ p² - 1 = 2t`, hence `p ∣ 1`.
    have h4 : (p : ℤ) ∣ (p : ℤ) * p - 1 := by
      have : (p : ℤ) * p - 1 = 2 * t := by
        rw [hpk]
        push_cast [ht]
        ring
      rw [this]
      exact dvd_mul_of_dvd_right h3 _
    have h5 : (p : ℤ) ∣ 1 := by
      have := dvd_sub (dvd_mul_right (p : ℤ) p) h4
      simpa using this
    exact hpz.not_dvd_one h5
  · -- `p ∣ Q` would give `p ∣ p² - 4Q = 5`.
    have h4 : (p : ℤ) ∣ s.q := by
      have := hpz.dvd_of_dvd_pow h3
      simpa using this
    have h5 : (p : ℤ) ∣ 5 := by
      rw [← hdisc, hsp]
      exact dvd_sub (dvd_pow_self _ two_ne_zero) (h4.mul_left _)
    have h6 : (p : ℤ) ∣ 1 := by
      rw [← huv]
      exact dvd_add (h5.mul_left _) (dvd_mul_left _ _)
    exact hpz.not_dvd_one h6

end Square

/-! ### Products of two primes -/

section TwoPrimes

end TwoPrimes

/-! ### Shifting a two-prime $D$-Carmichael number -/

section Shift

variable {D : ℤ} {p q : ℕ}

-- If `pq` is `D`-Carmichael with `p < q`, then so is every product `PQ` of primes with
-- `P = p + Dx` and `Q = q + Dx`, with the same signs, and it is primary.
private theorem shift_facts (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h : IsDCarmichael D (p * q)) {x : ℤ} {P Q : ℕ} (hPx : (P : ℤ) = p + D * x)
    (hQx : (Q : ℤ) = q + D * x) (hP : P.Prime) (hQ : Q.Prime) :
    Q = P + 2 ∧ jacobiSym D P = -1 ∧ jacobiSym D Q = 1 ∧ IsDCarmichael D (P * Q) ∧
      IsPrimaryDCarmichael D (P * Q) := by
  have hD := h.1
  obtain ⟨hq2, hjp, hjq⟩ := (isDCarmichael_mul_iff hD hp hq hpq).mp h
  have hodd := h.2.1
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ Odd 2) (Nat.odd_mul.mp hodd).1
  have hgap : Q = P + 2 := by
    have : (Q : ℤ) = P + 2 := by rw [hQx, hPx, hq2]; push_cast; ring
    exact_mod_cast this
  have hP2 : P ≠ 2 := by
    rintro rfl
    rw [hgap] at hQ
    exact (by decide : ¬ Nat.Prime (2 + 2)) hQ
  have hjP : jacobiSym D P = -1 := by
    rw [jacobiSym_prime_add_mul_eq hp hp2 hP hP2 hD hPx, hjp]
  have hjQ : jacobiSym D Q = 1 := by
    have := hp.two_le
    have := hP.two_le
    rw [jacobiSym_prime_add_mul_eq hq (by omega) hQ (by omega) hD hQx, hjq]
  have hPQ : P < Q := by omega
  have hcarm : IsDCarmichael D (P * Q) :=
    (isDCarmichael_mul_iff hD hP hQ hPQ).mpr ⟨hgap, hjP, hjQ⟩
  refine ⟨hgap, hjP, hjQ, hcarm, hcarm, fun r hr => ?_⟩
  have hjn : jacobiSym D (P * Q) = -1 := by
    rw [jacobiSym.mul_right' D hP.ne_zero hQ.ne_zero, hjP, hjQ]
    norm_num
  rw [Nat.primeFactors_mul hP.ne_zero hQ.ne_zero, hP.primeFactors, hQ.primeFactors,
    Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hr
  have hP3 : 3 ≤ P := by
    have := hP.two_le
    omega
  rcases hr with rfl | rfl
  · have hsum : lucasDigitSum D r (r * Q) = 2 * jacobiSym D r + jacobiSym D r ^ 2 := by
      rw [lucasDigitSum, hgap, Nat.digits_base_mul (by omega) (by omega),
        show r + 2 = 2 + r * 1 by ring, Nat.digits_add r (by omega) 2 1 (by omega) (by omega),
        Nat.digits_of_lt r 1 one_ne_zero (by omega)]
      simp
    rw [hsum, hjn, hjP]
    norm_num
    positivity
  · have hsum : lucasDigitSum D r (P * r) = P := by
      rw [lucasDigitSum, show Nat.digits r (P * r) = [0, P] by
        simpa [mul_comm, Nat.digits_of_lt r P (by omega) hPQ] using
          Nat.digits_base_mul (b := r) (m := P) (by omega) hP.pos, hjQ]
      simp
    rw [hsum, hjn, hjQ]
    have : ((r : ℕ) : ℤ) = P + 2 := by exact_mod_cast hgap
    rw [abs_le]
    constructor <;> omega

-- No prime divides every value of `(Dx + a)(Dx + b)` when `D` is coprime to the odd number `ab`.
private theorem admissible_pair {a b : ℤ} (hcop : IsCoprime D (a * b)) (hodd : Odd (a * b))
    (ℓ : ℕ) (hℓ : ℓ.Prime) : ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (D * x + a) * (D * x + b) := by
  have hℓz : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  by_cases hD : (ℓ : ℤ) ∣ D
  · refine ⟨0, fun h => ?_⟩
    simp only [mul_zero, zero_add] at h
    exact hℓz.not_isUnit (hcop.isUnit_of_dvd' hD h)
  by_cases h2 : ℓ = 2
  · subst h2
    refine ⟨0, fun h => ?_⟩
    simp only [mul_zero, zero_add] at h
    exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (by exact_mod_cast h))
  by_contra hall
  simp only [not_exists, not_not] at hall
  have h3 : 3 ≤ ℓ := by
    have := hℓ.two_le
    omega
  have key (x : ℤ) : (ℓ : ℤ) ∣ D * x + a ∨ (ℓ : ℤ) ∣ D * x + b := hℓz.dvd_or_dvd (hall x)
  have hsub (x y c : ℤ) (hx : (ℓ : ℤ) ∣ D * x + c) (hy : (ℓ : ℤ) ∣ D * y + c) :
      (ℓ : ℤ) ∣ x - y := by
    have h := dvd_sub hx hy
    rw [show D * x + c - (D * y + c) = D * (x - y) by ring] at h
    exact (hℓz.dvd_or_dvd h).resolve_left hD
  have h1 : ¬ (ℓ : ℤ) ∣ 1 := fun h => by
    have := Int.natCast_dvd_natCast.mp (by simpa using h : (ℓ : ℤ) ∣ ((1 : ℕ) : ℤ))
    have := Nat.le_of_dvd one_pos this
    omega
  have h2' : ¬ (ℓ : ℤ) ∣ 2 := fun h => by
    have := Int.natCast_dvd_natCast.mp (by simpa using h : (ℓ : ℤ) ∣ ((2 : ℕ) : ℤ))
    have := Nat.le_of_dvd two_pos this
    omega
  rcases key 0 with k0 | k0 <;> rcases key 1 with k1 | k1 <;> rcases key 2 with k2 | k2
  · exact h1 (by simpa using hsub 1 0 a k1 k0)
  · exact h1 (by simpa using hsub 1 0 a k1 k0)
  · exact h2' (by simpa using hsub 2 0 a k2 k0)
  · exact h1 (by simpa using hsub 2 1 b k2 k1)
  · exact h1 (by simpa using hsub 2 1 a k2 k1)
  · exact h2' (by simpa using hsub 2 0 b k2 k0)
  · exact h1 (by simpa using hsub 1 0 b k1 k0)
  · exact h1 (by simpa using hsub 1 0 b k1 k0)

-- The shifted pair, with the factors as natural numbers.
private theorem shift_natAbs (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h : IsDCarmichael D (p * q)) {x : ℤ} (hP0 : 0 < (p : ℤ) + D * x)
    (hP : ((p : ℤ) + D * x).natAbs.Prime) (hQ0 : 0 < (q : ℤ) + D * x)
    (hQ : ((q : ℤ) + D * x).natAbs.Prime) :
    IsPrimaryDCarmichael D (((p : ℤ) + D * x) * ((q : ℤ) + D * x)).natAbs ∧
      (((p : ℤ) + D * x) * ((q : ℤ) + D * x)).natAbs.primeFactorsList.map
        (fun r => jacobiSym D r) = [-1, 1] := by
  have hPx : ((((p : ℤ) + D * x).natAbs : ℕ) : ℤ) = p + D * x := Int.natAbs_of_nonneg hP0.le
  have hQx : ((((q : ℤ) + D * x).natAbs : ℕ) : ℤ) = q + D * x := Int.natAbs_of_nonneg hQ0.le
  obtain ⟨hgap, hjP, hjQ, -, hprim⟩ := shift_facts hp hq hpq h hPx hQx hP hQ
  rw [Int.natAbs_mul]
  refine ⟨hprim, ?_⟩
  rw [((Nat.primeFactorsList_unique
    (l := [((p : ℤ) + D * x).natAbs, ((q : ℤ) + D * x).natAbs]) (by simp)
    (by simp [hP, hQ])).eq_of_sortedLE (List.sortedLE_iff_pairwise.mpr (by simp; omega))
    (Nat.primeFactorsList_sorted _)).symm]
  simp [hjP, hjQ]

private theorem isUniversalLinearDForm_pair (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h : IsDCarmichael D (p * q)) :
    IsUniversalLinearDForm D [-1, 1] [(D, p), (D, q)] := by
  have hD0 : D ≠ 0 := by
    rintro rfl
    have hu := Int.isUnit_iff.mp (isCoprime_zero_left.mp h.2.2.2.2.1)
    have := h.2.2.1
    omega
  have hcop := h.2.2.2.2.1
  have hodd : Odd ((p : ℤ) * q) := by exact_mod_cast h.2.1
  rw [Nat.cast_mul] at hcop
  have hcop' := hcop
  rw [IsCoprime.mul_right_iff] at hcop'
  refine ⟨?_, fun ℓ hℓ => ?_, fun x hx => ?_⟩
  · intro ab hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl
    · exact ⟨hD0, Int.isCoprime_iff_gcd_eq_one.mp hcop'.1⟩
    · exact ⟨hD0, Int.isCoprime_iff_gcd_eq_one.mp hcop'.2⟩
  · obtain ⟨x, hx⟩ := admissible_pair hcop hodd ℓ hℓ
    exact ⟨x, by simpa using hx⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
    obtain ⟨⟨hP0, hP⟩, hQ0, hQ⟩ := hx
    rw [add_comm] at hP0 hP hQ0 hQ
    have := shift_natAbs hp hq hpq h hP0 hP hQ0 hQ
    rw [Int.natAbs_mul] at this
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [add_comm (D * x), add_comm (D * x)]
    exact ⟨this.1.1, this.2⟩

private theorem infinite_primary_pair
    (hk : ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
      (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
      {x : ℕ | ∀ ab ∈ l,
        0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h : IsDCarmichael D (p * q)) :
    {n : ℕ | IsPrimaryDCarmichael D n ∧
      n.primeFactorsList.map (fun r => jacobiSym D r) = [-1, 1]}.Infinite := by
  have hD0 : D ≠ 0 := by
    rintro rfl
    have hu := Int.isUnit_iff.mp (isCoprime_zero_left.mp h.2.2.2.2.1)
    have := h.2.2.1
    omega
  have hcop := h.2.2.2.2.1
  rw [Nat.cast_mul] at hcop
  have hodd : Odd ((p : ℤ) * q) := by exact_mod_cast h.2.1
  have hcopA : IsCoprime |D| ((p : ℤ) * q) := by
    rcases abs_choice D with hA | hA <;> rw [hA]
    · exact hcop
    · exact hcop.neg_left
  have hA1 : 1 ≤ |D| := Int.one_le_abs hD0
  have hS := hk [(|D|, p), (|D|, q)] (by
      intro ab hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl <;> exact hA1)
    (fun ℓ hℓ => by
      obtain ⟨x, hx⟩ := admissible_pair hcopA hodd ℓ hℓ
      exact ⟨x, by simpa using hx⟩)
  have hσ : D * D.sign = |D| := by
    rw [mul_comm, Int.sign_mul_self_eq_natAbs, Int.abs_eq_natAbs]
  let f : ℕ → ℕ := fun x => (((p : ℤ) + D * (D.sign * x)) * ((q : ℤ) + D * (D.sign * x))).natAbs
  have hfx (x : ℕ) : ((p : ℤ) + D * (D.sign * x)) = |D| * x + p := by
    rw [← mul_assoc, hσ, add_comm]
  have hfx' (x : ℕ) : ((q : ℤ) + D * (D.sign * x)) = |D| * x + q := by
    rw [← mul_assoc, hσ, add_comm]
  refine ((hS.image (f := f) ?_).mono ?_)
  · intro x _ y _ hxy
    simp only [f, hfx, hfx'] at hxy
    have hpos (z : ℕ) : 0 < (|D| * z + p) * (|D| * z + q) := by
      have := hp.pos
      have := hq.pos
      positivity
    have hxy' : (|D| * x + p) * (|D| * x + q) = (|D| * y + p) * (|D| * y + q) := by
      rw [← Int.natAbs_of_nonneg (hpos x).le, ← Int.natAbs_of_nonneg (hpos y).le, hxy]
    have hmono (u v : ℕ) (huv : u < v) :
        (|D| * u + p) * (|D| * u + q) < (|D| * v + p) * (|D| * v + q) := by
      have huv' : (u : ℤ) < v := by exact_mod_cast huv
      have h1 : |D| * u + p < |D| * v + p := by nlinarith
      have h2 : |D| * u + q < |D| * v + q := by nlinarith
      have hp0 : (0 : ℤ) ≤ |D| * u + p := by positivity
      have hq0 : (0 : ℤ) ≤ |D| * u + q := by positivity
      exact mul_lt_mul'' h1 h2 hp0 hq0
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd hxy' (hmono x y hlt).ne
    · exact absurd hxy' (hmono y x hlt).ne'
  · rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hx
    obtain ⟨⟨hP0, hP⟩, hQ0, hQ⟩ := hx
    rw [← hfx] at hP0 hP
    rw [← hfx'] at hQ0 hQ
    exact shift_natAbs hp hq hpq h hP0 hP hQ0 hQ

end Shift

/-! ### Two-factor $5$-Carmichael numbers -/

section Five

private theorem five_two_factor (n : ℕ) :
    (IsDCarmichael 5 n ∧ n.primeFactorsList.length = 2) ↔
      ∃ x : ℕ, 1 ≤ x ∧ (10 * x + 7).Prime ∧ (10 * x + 9).Prime ∧
        n = (10 * x + 7) * (10 * x + 9) := by
  have h5 : (5 : ℤ) % 4 = 0 ∨ (5 : ℤ) % 4 = 1 := Or.inr (by decide)
  constructor
  · rintro ⟨h, hlen⟩
    obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp hlen
    have hn0 : n ≠ 0 := by
      have := h.2.2.1
      omega
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
    have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
    have hn : n = p * q := by
      rw [← Nat.prod_primeFactorsList hn0, hpq]
      simp
    have hle : p ≤ q := by
      have := Nat.primeFactorsList_sorted n
      rw [hpq, List.sortedLE_iff_pairwise] at this
      simpa using this
    rw [hn] at h
    rcases hle.lt_or_eq with hlt | rfl
    · obtain ⟨hq2, hjp, hjq⟩ := (isDCarmichael_mul_iff h5 hp hq hlt).mp h
      have hpo : Odd p := (Nat.odd_mul.mp h.2.1).1
      have hqo : Odd q := (Nat.odd_mul.mp h.2.1).2
      rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl,
        jacobiSym.quadratic_reciprocity_one_mod_four (by decide) hpo, jacobiSym.mod_left] at hjp
      rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl,
        jacobiSym.quadratic_reciprocity_one_mod_four (by decide) hqo, jacobiSym.mod_left] at hjq
      have hp5 : p % 5 = 2 := by
        rcases (by omega : (p : ℤ) % 5 = 0 ∨ (p : ℤ) % 5 = 1 ∨ (p : ℤ) % 5 = 2 ∨
            (p : ℤ) % 5 = 3 ∨ (p : ℤ) % 5 = 4) with hr | hr | hr | hr | hr
        · rw [Nat.cast_ofNat, hr] at hjp
          norm_num at hjp
        · rw [Nat.cast_ofNat, hr] at hjp
          norm_num at hjp
        · omega
        · rw [Nat.cast_ofNat, show (q : ℤ) % 5 = 0 by omega] at hjq
          norm_num at hjq
        · rw [Nat.cast_ofNat, hr] at hjp
          norm_num at hjp
      obtain ⟨k, hk⟩ := hpo
      refine ⟨p / 10, ?_, ?_, ?_, ?_⟩
      · by_contra h0
        have hp7 : p = 7 := by omega
        rw [hq2, hp7] at hq
        exact (by decide : ¬ Nat.Prime (7 + 2)) hq
      · rwa [show 10 * (p / 10) + 7 = p by omega]
      · rwa [show 10 * (p / 10) + 9 = q by omega]
      · rw [hn, show 10 * (p / 10) + 7 = p by omega, show 10 * (p / 10) + 9 = q by omega]
    · exact absurd h (not_isDCarmichael_five_mul_self hp)
  · rintro ⟨x, -, hP, hQ, rfl⟩
    have hlt : 10 * x + 7 < 10 * x + 9 := by omega
    have hjP : jacobiSym 5 (10 * x + 7) = -1 := by
      rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl,
        jacobiSym.quadratic_reciprocity_one_mod_four (by decide) ⟨5 * x + 3, by ring⟩,
        jacobiSym.mod_left, show ((10 * x + 7 : ℕ) : ℤ) % ((5 : ℕ) : ℤ) = 2 by omega]
      norm_num
    have hjQ : jacobiSym 5 (10 * x + 9) = 1 := by
      rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl,
        jacobiSym.quadratic_reciprocity_one_mod_four (by decide) ⟨5 * x + 4, by ring⟩,
        jacobiSym.mod_left, show ((10 * x + 9 : ℕ) : ℤ) % ((5 : ℕ) : ℤ) = 4 by omega]
      norm_num
    refine ⟨(isDCarmichael_mul_iff h5 hP hQ hlt).mpr ⟨by ring, hjP, hjQ⟩, ?_⟩
    rw [((Nat.primeFactorsList_unique (l := [10 * x + 7, 10 * x + 9]) (by simp)
      (by simp [hP, hQ])).eq_of_sortedLE (List.sortedLE_iff_pairwise.mpr (by simp))
      (Nat.primeFactorsList_sorted _)).symm]
    rfl

end Five

/-! ### Theorem 4 -/

/-- **Two-prime-factor $D$-Carmichael numbers.** Let $D$ be an integer and assume the prime
$k$-tuples conjecture (the paper's Conjecture 1) in the following form: for every finite list
of linear forms $a_i x + b_i$ with integers $a_i \ge 1$ and $b_i$ such that for every prime
$\ell$ there is an integer $x$ with $\ell \nmid \prod_i (a_i x + b_i)$, there are infinitely
many natural numbers $x$ at which every $a_i x + b_i$ is a positive prime.
Then, first, for all primes $p < q$ such that $pq$ is a $D$-Carmichael number: the product of
the linear factors $Dx + p$ and $Dx + q$ is a universal $D$-form with respect to the signature
$(-1, 1)$; $q = p + 2$; for every integer $x$ at which $p + Dx$ and $q + Dx$ are both positive
primes, their product is a primary $D$-Carmichael number; and there are infinitely many
primary $D$-Carmichael numbers $n$ whose Jacobi symbols $(D \mid \cdot)$ at the prime factors
of $n$, listed in increasing order with multiplicity, are $-1, 1$. Second, a natural number
$n$ is a $5$-Carmichael number with exactly two prime factors counted with multiplicity if and
only if $n = (10x + 7)(10x + 9)$ for some natural number $x \ge 1$ with $10x + 7$ and
$10x + 9$ both prime.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 4 (`integers-2026-A102-thm-4`). -/
public theorem twoFactor_isDCarmichael {D : ℤ}
    (hk : ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
      (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
      {x : ℕ | ∀ ab ∈ l,
        0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite) :
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → IsDCarmichael D (p * q) →
      IsUniversalLinearDForm D [-1, 1] [(D, p), (D, q)] ∧ q = p + 2 ∧
        (∀ x : ℤ, 0 < (p : ℤ) + D * x → ((p : ℤ) + D * x).natAbs.Prime →
          0 < (q : ℤ) + D * x → ((q : ℤ) + D * x).natAbs.Prime →
          IsPrimaryDCarmichael D (((p : ℤ) + D * x) * ((q : ℤ) + D * x)).natAbs) ∧
        {n : ℕ | IsPrimaryDCarmichael D n ∧
          n.primeFactorsList.map (fun r => jacobiSym D r) = [-1, 1]}.Infinite) ∧
    ∀ n : ℕ, (IsDCarmichael 5 n ∧ n.primeFactorsList.length = 2) ↔
      ∃ x : ℕ, 1 ≤ x ∧ (10 * x + 7).Prime ∧ (10 * x + 9).Prime ∧ n = (10 * x + 7) * (10 * x + 9)
    := by
  refine ⟨fun p q hp hq hpq h => ⟨isUniversalLinearDForm_pair hp hq hpq h,
    ((isDCarmichael_mul_iff h.1 hp hq hpq).mp h).1,
    fun x hP0 hP hQ0 hQ => (shift_natAbs hp hq hpq h hP0 hP hQ0 hQ).1,
    infinite_primary_pair hk hp hq hpq h⟩, five_two_factor⟩

end

end MetaMathlibExt
