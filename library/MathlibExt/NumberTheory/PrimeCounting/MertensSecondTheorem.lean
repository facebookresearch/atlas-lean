/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import MathlibExt.NumberTheory.PrimeCounting.DusartMertensReciprocalSumDefs
import MathlibExt.NumberTheory.PrimeCounting.CalzadoTotientsFifthToHalf

/-!
# Mertens' second theorem

The sum of the reciprocals of the primes up to `x` minus `log log x` converges, as `x → ∞`, to
the Meissel–Mertens constant `meisselMertensConstant`. That the limit exists is
`calzado_sum_inv_totient_fifth_to_half_tendsto.exists_tendsto_sum_prime_recip_sub_loglog`; since
`meisselMertensConstant` is defined as this limit, the limit is that constant. Rounding a real
cutoff down to a natural number changes `log log x` by a vanishing amount, which gives the form
for real cutoffs.

## References

* [F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie*][mertens1874beitrag]
  (not read; unverified)
* [E. Kowalski, *Arithmetic Randonnée: An introduction to probabilistic number theory*
  (Corollary C.3.4)][kowalski2021arithmetic]
-/

namespace MetaMathlibExt

public section

open Filter Real Topology

/-- **Mertens' second theorem.** With $p$ ranging over the primes and $\log$ the natural
logarithm,
$$
\sum_{p \le n} \frac{1}{p} - \log \log n \longrightarrow B \qquad (n \to \infty)
$$
over the natural numbers $n$, where $B$ is the Meissel–Mertens constant `meisselMertensConstant`,
defined as this limit. The primes at most $n$ are `n.primesLE`. It is a corollary of
`calzado_sum_inv_totient_fifth_to_half_tendsto.exists_tendsto_sum_prime_recip_sub_loglog`, which
shows that the limit exists.

Source: [F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie* (pp. 46–62)][mertens1874beitrag]
(not read; unverified); [E. Kowalski, *Arithmetic Randonnée: An introduction to probabilistic
number theory* (Corollary C.3.4)][kowalski2021arithmetic], which states the stronger form
$\sum_{p \le x} 1/p = \log \log x + C + O(1/\log x)$. -/
theorem tendsto_sum_primesLE_one_div_sub_log_log :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, 1 / (p : ℝ)) - log (log n))
      atTop (𝓝 meisselMertensConstant) := by
  obtain ⟨C, hC⟩ :=
    calzado_sum_inv_totient_fifth_to_half_tendsto.exists_tendsto_sum_prime_recip_sub_loglog
  have hC' := hC
  simp only [Nat.primesLE_eq_filter_range] at hC'
  rwa [show meisselMertensConstant = C from hC'.limUnder_eq]

/-- **Mertens' second theorem for a real cutoff.** With $p$ ranging over the primes and $\log$
the natural logarithm,
$$
\sum_{p \le x} \frac{1}{p} - \log \log x \longrightarrow B \qquad (x \to \infty)
$$
over the real numbers $x$, where $B$ is the Meissel–Mertens constant `meisselMertensConstant`.
The primes at most $x$ are `⌊x⌋₊.primesLE`.

Source: [F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie* (pp. 46–62)][mertens1874beitrag]
(not read; unverified); [E. Kowalski, *Arithmetic Randonnée: An introduction to probabilistic
number theory* (Corollary C.3.4)][kowalski2021arithmetic], which states the stronger form
$\sum_{p \le x} 1/p = \log \log x + C + O(1/\log x)$. -/
theorem tendsto_sum_primesLE_floor_one_div_sub_log_log :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ ⌊x⌋₊.primesLE, 1 / (p : ℝ)) - log (log x)) atTop
      (𝓝 meisselMertensConstant) := by
  have h := (tendsto_sum_primesLE_one_div_sub_log_log.comp
    (tendsto_nat_floor_atTop (α := ℝ))).sub
    calzado_sum_inv_totient_fifth_to_half_tendsto.tendsto_log_log_sub_log_log_floor
  rw [sub_zero] at h
  refine h.congr fun x ↦ ?_
  simp only [Function.comp_apply]
  ring

end

end MetaMathlibExt
