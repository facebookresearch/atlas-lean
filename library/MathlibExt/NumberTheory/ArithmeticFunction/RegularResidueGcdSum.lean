/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RegularResidues
public import MathlibExt.NumberTheory.UnitaryDivisor
public import Mathlib.Data.Nat.Totient

/-!
# The gcd sum over regular residue classes

## References

* L. Tóth, *A Survey of Gcd-Sum Functions*, §5.4.
-/

namespace Nat
open Finset

open scoped Classical in
/-- **Gcd sum over regular residues.** Let $n>0$. Summing $\gcd(n,a)$ over the residues
$0\le a<n$ for which $a^2x\equiv a\pmod n$ is solvable gives $\sum_{d\parallel n}d\varphi(n/d)$,
where $d\parallel n$ means $d$ is a unitary divisor of $n$.

Source: L. Tóth, [*A Survey of Gcd-Sum Functions*](https://cs.uwaterloo.ca/journals/JIS/VOL13/Toth/toth10.pdf), §5.4, (69)–(70), p. 15. -/
public theorem sum_gcd_regular_residues {n : ℕ} (hn : 0 < n) :
    (∑ a ∈ (range n).filter (fun a : ℕ => ∃ x : ℤ, (a : ℤ)^2 * x ≡ a [ZMOD (n : ℤ)]),
      n.gcd a) = ∑ d ∈ n.unitaryDivisors, d * (n/d).totient := by
  classical
  let F (d : ℕ) := if d ∈ n.unitaryDivisors then d else 0
  have he (a : ℕ) : (∃ x : ℤ, (a : ℤ)^2 * x ≡ a [ZMOD (n : ℤ)]) ↔
      n.gcd a ∈ n.unitaryDivisors := by
    obtain ⟨h₁, h₂⟩ := isRegularMod_iff_gcd_sq_eq_gcd hn (a : ℤ)
    rw [Nat.mem_unitaryDivisors, and_iff_right (Nat.gcd_dvd_left ..), and_iff_right hn.ne']
    simpa only [Int.natAbs_natCast, Nat.gcd_comm a n] using h₁.trans h₂
  rw [sum_filter]
  simp_rw [he]
  change ∑ a ∈ range n, F (n.gcd a) = _
  have hm (a : ℕ) (_ : a ∈ range n) : n.gcd a ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left .., hn.ne'⟩
  rw [← sum_fiberwise_of_maps_to' hm F, Nat.unitaryDivisors, sum_filter]
  apply sum_congr rfl
  intro d hd
  rw [sum_const, ← Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]
  by_cases h : d.Coprime (n/d) <;> simp [F, Nat.mem_unitaryDivisors, Nat.dvd_of_mem_divisors hd,
    hn.ne', h, mul_comm]

open scoped Classical in
/-- **Gcd sum over regular residues, including zero.** For every $n \in \mathbb{N}$,
$$
\sum_{\substack{0 \le a < n \\ \exists x \in \mathbb{Z}:\ a^2 x \equiv a \pmod n}} \gcd(n,a)
= \sum_{d \parallel n} d\,\varphi(n/d),
$$
where $d \parallel n$ means that $d$ is a positive
divisor of $n$ with $\gcd(d,n/d)=1$, and $\varphi$ is Euler's totient function. For $n=0$ the
range $0 \le a < n$ is empty, and $0$ has no unitary divisors under the convention used here.
Both sums are therefore zero.

Source: [L. Tóth, *A Survey of Gcd-Sum Functions* (§5.4, (69)–(70), p. 15)][toth2010gcdsum]
for the positive-$n$ identity with representatives $1 \le a \le n$. The $n=0$ case is an
extension proved here. -/
public theorem sum_gcd_regular_residues_eq_sum_unitaryDivisors {n : ℕ} :
    (∑ a ∈ (range n).filter (fun a : ℕ => ∃ x : ℤ, (a : ℤ)^2 * x ≡ a [ZMOD (n : ℤ)]),
      n.gcd a) = ∑ d ∈ n.unitaryDivisors, d * (n/d).totient := by
  by_cases h : n = 0
  · subst n
    simp
  · exact sum_gcd_regular_residues (Nat.pos_of_ne_zero h)

end Nat
