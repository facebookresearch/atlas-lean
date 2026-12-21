/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.WeightedDavenportPrimePow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Weighted Davenport constants for equal prime-power factors

For a prime $p$, $1 \le a \le e$ and $1 \le r$, the $A$-weighted Davenport constant of
$(\mathbb{Z}/p^e\mathbb{Z})^r$ is $1 + r(p^a - 1)$ when $A$ is a finite set of natural numbers
with $p^{e-a} \in A \subseteq \{1, \ldots, \lceil p^e/(p^a-1) \rceil-1\}$.

## References

* Md Ibrahim Molla, *New Families of Weight Sets Yielding Prescribed Weighted Zero-Sum
  Constants*, INTEGERS 26 (2026), Article A89, pp. 1–14, Corollary 3 (p. 13).
  The proof uses Lemma 1 and Theorem 7(i)–(ii).
  https://math.colgate.edu/~integers/aa89/aa89.pdf
* `MathlibExt.Combinatorics.Additive.WeightedDavenportPrimePow` formalizes the two cases of
  Theorem 7. `MathlibExt.Combinatorics.Additive.WeightedDavenport` supplies the nested ceiling
  identity `ceilDiv_ceilDiv_sub_one_sub_one_of_dvd` from Lemma 1.
-/

namespace MetaMathlibExt

/-- **Weighted Davenport constant of $(\mathbb{Z}/p^e\mathbb{Z})^r$.** Let $p$ be a prime and let
$a, e, r$ be natural numbers with $1 \le a \le e$ and $r \ge 1$. Let $A$ be a finite set of
natural numbers with $p^{e-a} \in A \subseteq \{1, \dots, \lceil p^e/(p^a - 1) \rceil - 1\}$.
Then the $A$-weighted Davenport constant of $(\mathbb{Z}/p^e\mathbb{Z})^r$ is
$D_A((\mathbb{Z}/p^e\mathbb{Z})^r) = 1 + r(p^a - 1)$.

Source: Md Ibrahim Molla, *New Families of Weight Sets Yielding Prescribed Weighted Zero-Sum
Constants*, INTEGERS 26 (2026), Article A89, Corollary 3 (`integers-2026-A89-cor-3`). -/
public theorem weightedDavenport_pi_zmod_prime_pow_const (p e a r : ℕ) (hp : p.Prime)
    (ha : 1 ≤ a) (hae : a ≤ e) (hr : 1 ≤ r) (A : Finset ℕ) (hmem : p ^ (e - a) ∈ A)
    (hsub : A ⊆ Finset.Icc 1 (p ^ e ⌈/⌉ (p ^ a - 1) - 1)) :
    weightedDavenport A ((_ : Fin r) → ZMod (p ^ e)) = ((1 + r * (p ^ a - 1) : ℕ) : ℕ∞) := by
  let β := p ^ e ⌈/⌉ (p ^ a - 1) - 1
  have hq : 2 ≤ p ^ a := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp ha) hp.one_lt
  have hceil : p ^ e ⌈/⌉ β = p ^ a :=
    ceilDiv_ceilDiv_sub_one_sub_one_of_dvd _ _ hq
      (hq.trans (Nat.pow_le_pow_right hp.pos hae)) (pow_dvd_pow p hae)
  suffices h : weightedDavenport A (Fin r → ZMod (p ^ e)) =
      ((1 + ∑ _i : Fin r, (p ^ e ⌈/⌉ β - 1) : ℕ) : ℕ∞) by
    have hsum : ∑ _i : Fin r, (p ^ e ⌈/⌉ β - 1) = r * (p ^ a - 1) := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin, hceil]
    simpa only [hsum] using h
  by_cases hβ : β ∣ p ^ e
  · exact weightedDavenport_pi_zmod_prime_pow_of_dvd p r a hp hr (fun _ => e)
      monotone_const ha hae A hmem hsub hβ
  · have hs : 0 < p ^ e % β := Nat.pos_of_ne_zero (fun h => hβ (Nat.dvd_of_mod_eq_zero h))
    exact weightedDavenport_pi_zmod_prime_pow_of_not_dvd p r a hp hr (fun _ => e)
      monotone_const ha hae A hmem hsub hs (fun _ _ => by simpa using hs)

end MetaMathlibExt
