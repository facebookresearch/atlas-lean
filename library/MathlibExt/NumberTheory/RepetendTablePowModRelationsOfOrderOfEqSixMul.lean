/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.RepetendTable.OrderSix

/-!
# Residues of the powers of a repetend base of order `6 * p ^ j`

`MetaMathlibExt.pow_mod_relations_of_orderOf_eq_six_mul`: for a prime `p` with `p % 6 = 1`, put
`n = p ^ i` and `Q = p ^ j`, and let `B` have multiplicative order `6 * Q` modulo `n`. The
residues `B ^ (z * Q) % n` for `z = 2, 3, 4, 5` are determined by `B ^ Q % n`, and
`Q ^ 2 ≡ Q [MOD 6 * Q]`. The statement and its docstring are those of the wanted statement that
this module retires from `WantedExt.NumberTheory.RepetendTableWanted`.

## Implementation notes

`B ^ Q % n` has order six modulo `n`, and the four residue relations are those of
`MetaMathlibExt.pow_mod_eqs_of_orderOf_eq_six` (`MathlibExt.NumberTheory.RepetendTable.OrderSix`)
for `t = 1`, applied to it.
-/

namespace MetaMathlibExt

/-- **Relations among the powers $B^{zp^j} \bmod p^i$ for a base of order $6p^j$.** Let $p$ be a
prime with $p \equiv 1 \pmod 6$, let $i$ and $j$ be natural numbers, put $n = p^i$ and $Q = p^j$,
and let $B$ be a natural number whose multiplicative order modulo $n$ is $6Q$. Write
$B_z = B^z \bmod n$. Then $B_{2Q} = B_Q - 1$, $B_{4Q} = B_{5Q} - 1$, $B_Q + B_{5Q} = n + 1$ and
$B_{3Q} = n - 1$; moreover $Q^2 \equiv Q \pmod{6Q}$.

Since $B^{6Q} \equiv 1 \pmod n$, the residues $B_{5Q}$ and $B_{4Q}$ are those of $B^{-Q}$ and
$B^{-2Q}$. The paper assumes $j \ge 1$ and $i \ge 2j$; these are not needed here.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 13 (`integers-2025-A26-lem-13`). -/
public theorem pow_mod_relations_of_orderOf_eq_six_mul (p i j B : ℕ) (hp : p.Prime)
    (hp6 : p % 6 = 1)
    (hB : orderOf (B : ZMod (p ^ i)) = 6 * p ^ j) :
    let n := p ^ i
    let Q := p ^ j
    B ^ (2 * Q) % n = B ^ Q % n - 1 ∧ B ^ (4 * Q) % n = B ^ (5 * Q) % n - 1 ∧
      B ^ Q % n + B ^ (5 * Q) % n = n + 1 ∧ B ^ (3 * Q) % n = n - 1 ∧ Q ^ 2 ≡ Q [MOD 6 * Q] := by
  intro n Q
  have hQ : 0 < Q := pow_pos hp.pos j
  -- The modulus is not `1`, since the order is at least `6`.
  have hi : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exfalso
      have h1 : orderOf (B : ZMod (p ^ 0)) = 1 := by
        rw [pow_zero]; exact orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)
      rw [h1] at hB
      have : 6 ≤ 6 * p ^ j := Nat.le_mul_of_pos_right 6 hQ
      omega
    · exact h
  have hn : 1 < n := Nat.one_lt_pow hi.ne' hp.one_lt
  -- `c = B ^ Q % n` has order six modulo `n`.
  set c := B ^ Q % n with hc
  have hcn : c < n := Nat.mod_lt _ (by omega)
  have hcast : (c : ZMod n) = (B : ZMod n) ^ Q := by
    rw [hc, ZMod.natCast_mod, Nat.cast_pow]
  have hord : orderOf (c : ZMod (1 * p ^ i)) = 6 := by
    rw [one_mul]
    change orderOf (c : ZMod n) = 6
    rw [hcast, orderOf_pow' _ hQ.ne', show orderOf (B : ZMod n) = 6 * Q from hB,
      Nat.gcd_mul_left_left, Nat.mul_div_cancel _ hQ]
  -- Lemma 35 for `t = 1`: the residues of the powers of `c`.
  obtain ⟨u, h2, h3, h4, h5, -, -, -⟩ :=
    pow_mod_eqs_of_orderOf_eq_six p i 1 c hp hp6 hi (Or.inl rfl) (by rw [one_mul]; exact hcn) hord
  simp only [one_mul, ite_true] at h2 h3 h4 h5
  -- The powers `B ^ (k * Q) % n` are the powers of `c` modulo `n`.
  have hpow (k : ℕ) : B ^ (k * Q) % p ^ i = c ^ k % p ^ i := by
    rw [mul_comm, pow_mul, hc, Nat.pow_mod]
  have hQ6 : Q % 6 = 1 := by
    simp only [Q, Nat.pow_mod, hp6, one_pow, Nat.one_mod]
  rw [show B ^ (2 * Q) % n = c ^ 2 % p ^ i from hpow 2,
    show B ^ (3 * Q) % n = c ^ 3 % p ^ i from hpow 3,
    show B ^ (4 * Q) % n = c ^ 4 % p ^ i from hpow 4,
    show B ^ (5 * Q) % n = c ^ 5 % p ^ i from hpow 5]
  change c ^ 2 % p ^ i = c - 1 ∧ c ^ 4 % p ^ i = c ^ 5 % p ^ i - 1 ∧ c + c ^ 5 % p ^ i = p ^ i + 1 ∧
    c ^ 3 % p ^ i = p ^ i - 1 ∧ Q ^ 2 ≡ Q [MOD 6 * Q]
  -- Name the residues, so that `omega` reads them as numbers.
  generalize c ^ 2 % p ^ i = r₂ at h2 ⊢
  generalize c ^ 3 % p ^ i = r₃ at h3 ⊢
  generalize c ^ 4 % p ^ i = r₄ at h4 ⊢
  generalize c ^ 5 % p ^ i = r₅ at h5 ⊢
  have hcn' : c < p ^ i := hcn
  generalize p ^ i = N at h2 h3 h4 h5 hcn' ⊢
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  -- `Q * (Q - 1)` is divisible by `6 * Q`, since `6` divides `Q - 1`.
  refine ((Nat.modEq_iff_dvd' (Nat.le_self_pow two_ne_zero Q)).mpr ?_).symm
  obtain ⟨m, hm⟩ : 6 ∣ Q - 1 := by omega
  exact ⟨m, by rw [sq, ← Nat.mul_sub_one, hm]; ring⟩

end MetaMathlibExt
