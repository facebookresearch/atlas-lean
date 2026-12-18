/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum

/-!
# Three as a generator at Fermat primes

A Fermat number of positive index is congruent to five modulo twelve. Quadratic reciprocity
therefore makes three a nonsquare when the Fermat number is prime. Its order divides a power
of two but not half that power, and hence is the full multiplicative group order.

## References

* K. Crisman, *Number Theory: In Context and Interactive*,
  [§17.5, Fact 17.5.1 and proof](https://math-cs.gordon.edu/ntic/ntic/section-quad-rec-apps.html).
-/

namespace MathlibExt.NumberTheory

private lemma two_nonsquare_three : ¬ ∃ t : ZMod 3, (2 : ZMod 3) = t * t := by decide

/-- **Three generates the units at a Fermat prime.** If $k>0$ and $F_k=2^{2^k}+1$ is prime,
then the residue of $3$ modulo $F_k$ has multiplicative order exactly $F_k-1$.

Source: K. Crisman, *Number Theory: In Context and Interactive*,
[§17.5, Fact 17.5.1](https://math-cs.gordon.edu/ntic/ntic/section-quad-rec-apps.html);
the exact order is derived here from the half-power computation in the proof of Pépin's test. -/
public theorem orderOf_three_fermatPrime {k : ℕ} (hk : 0 < k) (hp : (Nat.fermatNumber k).Prime) :
    orderOf (3 : ZMod (Nat.fermatNumber k)) = Nat.fermatNumber k - 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let p := Nat.fermatNumber (j + 1)
  let e := 2 ^ j
  have hform : p = 4 ^ e + 1 := by
    dsimp [p, e, Nat.fermatNumber]; rw [pow_succ', pow_mul]; norm_num
  have he : 0 < e := pow_pos (by decide) _
  have h4 : p % 4 = 1 := by
    rw [hform, ← Nat.sub_add_cancel he, pow_succ]; omega
  have h3 : p % 3 = 2 := by
    rw [hform, Nat.add_mod, Nat.pow_mod]; norm_num
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsym : legendreSym p 3 = -1 := by
    change legendreSym p ((3 : ℕ) : ℤ) = _
    rw [← legendreSym.quadratic_reciprocity_one_mod_four h4 (by decide : 3 ≠ 2), legendreSym.mod]
    have hm : (p : ℤ) % 3 = 2 := by exact_mod_cast h3
    norm_num only [Nat.cast_ofNat] at *
    rw [hm]; apply (legendreSym.eq_neg_one_iff 3).mpr
    exact two_nonsquare_three
  have hhalf := legendreSym.eq_pow p 3
  rw [hsym] at hhalf
  have hpower : (3 : ZMod p) ^ (p / 2) = -1 := by simpa using hhalf.symm
  let n := 2 ^ (j + 1) - 1
  have hn : 2 ^ (j + 1) = n + 1 := by dsimp [n]; exact (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  have hgroup : p - 1 = 2 ^ (n + 1) := by
    change 2 ^ 2 ^ (j + 1) + 1 - 1 = _; rw [Nat.add_sub_cancel, hn]
  have hf : p / 2 = 2 ^ n := by
    rw [pow_succ] at hgroup
    have := hp.two_le; change 2 ≤ p at this; omega
  change orderOf (3 : ZMod p) = p - 1
  rw [hgroup]; rw [hf] at hpower
  have : Fact (2 < p) := ⟨Nat.two_lt_fermatNumber _⟩
  apply orderOf_eq_prime_pow
  · rw [hpower]; exact ZMod.neg_one_ne_one
  · rw [pow_succ, pow_mul, hpower, neg_one_sq]

end MathlibExt.NumberTheory
