/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityStrongOddRank
import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility

/-! # Certificates for the odd-index branch of the strong Lucas test

For an odd composite $N > 1$ coprime to $Q(P^2-4Q)$, a divisor test on the odd part of
$N-(D/N)$ certifies both the ordinary and strong Lucas pseudoprime conditions for parameters
$P$ and $Q \ne 0$.

## References

- Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
  INTEGERS 25 (2025), Article A107, pp. 1–32. Proposition 2.3 (iii) (p. 3),
  Definition 3.1 (p. 6), Definition 3.10 (pp. 7–8), and Remark 3.11 (p. 8).
-/

namespace MetaMathlibExt

/-- **An odd-index divisibility certificate for Lucas pseudoprimes.** Let $P,Q$ be integers with
$Q \ne 0$, and $N>1$ an odd, nonprime natural number coprime to $Q(P^2-4Q)$. If
$N-(D/N)=2^s d$ with $d$ odd and $N \mid U_d$, where $(D/N)$ is the Jacobi symbol for the
Lucas discriminant $D=P^2-4Q$, then $N$ is both a Lucas pseudoprime and a strong Lucas pseudoprime
for these parameters.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Remark 3.11 (p. 8), in the case $N \mid U_d$. -/
public theorem isLucasPseudoprime_and_isStrongLucasPseudoprime_of_dvd_lucasU_oddPart
    (L : LucasSequenceParams) {N s d : ℕ} (hNodd : Odd N) (hNgt : 1 < N) (hNprime : ¬ N.Prime)
    (hQD : Int.gcd N (L.q * (L.p ^ 2 - 4 * L.q)) = 1) (hd : Odd d)
    (hindex : (N : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) N = ((2 ^ s * d : ℕ) : ℤ))
    (hU : (N : ℤ) ∣ lucasU L d) : IsLucasPseudoprime L N ∧ IsStrongLucasPseudoprime L N := by
  have hsd : lucasPseudoprimeIndex L N = 2 ^ s * d := by
    simp only [lucasPseudoprimeIndex, hindex, Int.toNat_natCast]
  refine ⟨⟨hNodd, hNgt, hNprime, hQD, ?_⟩, ⟨hNodd, hNgt, hNprime, hQD, s, d, hd, hsd, .inl hU⟩⟩
  rw [hsd]
  exact dvd_trans hU ((lucasU_two_mul_and_lucasU_dvd L).2.2 d _ (dvd_mul_left d _))

end MetaMathlibExt
