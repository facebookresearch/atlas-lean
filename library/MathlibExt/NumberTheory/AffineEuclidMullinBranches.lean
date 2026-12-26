/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

/-!
# Affine Euclid–Mullin steps and the first classical branches

## References

* P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
  Chapter 10, §5, pp. 143–144, Example 10.9.
-/

namespace MetaMathlibExt

/-- **Every affine Euclid–Mullin step introduces a fresh prime.**
Let $a$ be a nonzero integer, $c$ a positive natural number, and $L$ a duplicate-free list of
primes. Write $P$ for their product and assume $\gcd(|a|,cP)=1$ and $a+cP\ge2$. A prime
$q$ dividing $a+cP$ exists. Every such $q$ is new, and adjoining it preserves coprimality,
the lower bound, and the absence of repetitions, so the rule can be applied again.
The hypotheses $a\ne0$ and $0<c$ are Clark's standing assumptions; they follow from the
coprimality and lower-bound hypotheses, and the proof does not use them.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
Chapter 10, §5, p. 143. The assertion is expressed as an invariant of finite prefixes. -/
public theorem affine_euclid_mullin_step (a : ℤ) (_ha : a ≠ 0) (c : ℕ) (_hc : 0 < c)
    (L : List ℕ) (hl : ∀ x ∈ L, Nat.Prime x) (hd : L.Nodup)
    (hcop : a.natAbs.Coprime (c * L.prod)) (hpos : 2 ≤ a + (c * L.prod : ℕ)) :
    let N := a+(c*L.prod:ℕ)
    (∃ q : ℕ, q.Prime ∧ (q:ℤ) ∣ N) ∧ ∀ q : ℕ, q.Prime → (q:ℤ) ∣ N →
      q∉L ∧ (L++[q]).Nodup ∧ (∀ r ∈ L++[q], Nat.Prime r) ∧ a.natAbs.Coprime (c*(L++[q]).prod) ∧
        2 ≤ a+(c*(L++[q]).prod:ℕ) := by
  let M := c*L.prod; let N := a+(M:ℤ)
  have hN : 2 ≤ N := hpos
  obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd (n := N.toNat) (by omega)
  refine ⟨⟨q,hq,?_⟩,?_⟩
  · change (q:ℤ) ∣ N; rw [← Int.toNat_of_nonneg (by omega : 0 ≤ N)]
    exact_mod_cast hdiv
  · intro p hp hpn; change (p:ℤ) ∣ a+M at hpn
    have hn : ¬p ∣ M := by
      intro h; have h' : (p:ℤ) ∣ M := by exact_mod_cast h
      have hh : (p:ℤ) ∣ a := (dvd_add_left h').mp hpn
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd
        (by simpa using Int.natAbs_dvd_natAbs.mpr hh) h)
    have hn' : ¬p ∣ a.natAbs := by
      intro h; apply hn; have h' : (p:ℤ) ∣ a := Int.natCast_dvd.mpr h
      exact_mod_cast ((dvd_add_right h').mp hpn : (p:ℤ) ∣ M)
    have fresh : p ∉ L := fun H ↦ hn ((List.dvd_prod H).mul_left c)
    refine ⟨fresh,?_,?_,?_,?_⟩
    · rw [List.nodup_append]
      refine ⟨hd, by simp, ?_⟩
      intro x hx y hy
      obtain rfl := List.mem_singleton.mp hy
      exact fun heq => fresh (heq ▸ hx)
    · intro r hr; simp only [List.mem_append,List.mem_singleton] at hr
      exact hr.elim (hl r) (fun h ↦ h ▸ hp)
    · simpa only [List.prod_append,List.prod_cons,List.prod_nil,mul_one,← mul_assoc] using
        hcop.mul_right ((hp.coprime_iff_not_dvd.mpr hn').symm)
    · simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
      have hh : M ≤ M*p := Nat.le_mul_of_pos_right _ hp.pos
      change 2 ≤ a+((M*p:ℕ):ℤ); omega

/-- **The first fork of the classical Euclid–Mullin rule.**
Start with $2$ and at each step take a prime divisor of one plus the product of all previous
terms. The next three terms must be $3,7,43$; the next choices are exactly $13$ and $139$.
Choosing the smaller factor subsequently gives $53,5$, while the larger-factor branch after
$139$ gives $50207$. The displayed sets list all prime divisors at these steps.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
Chapter 10, §5, Example 10.9, pp. 143–144. The factorizations after the fork are derived here. -/
public theorem affine_euclid_mullin_branches :
    let P (l : List ℕ) := {q : ℕ | Nat.Prime q ∧ q ∣ l.prod+1}
    P [2]={3} ∧ P [2,3]={7} ∧ P [2,3,7]={43} ∧ P [2,3,7,43]={13,139} ∧
      P [2,3,7,43,13]={53,443} ∧ P [2,3,7,43,13,53]={5,248867} ∧ P [2,3,7,43,139]={5,50207} := by
  have one (p : ℕ) (hp : p.Prime) : {q : ℕ | q.Prime ∧ q ∣ p}={p} := by
    ext q; change (q.Prime ∧ q ∣ p) ↔ q=p
    exact ⟨fun h ↦ (Nat.prime_dvd_prime_iff_eq h.1 hp).mp h.2,
      fun h ↦ by subst q; exact ⟨hp,dvd_refl _⟩⟩
  have two (p r : ℕ) (hp : p.Prime) (hr : r.Prime) : {q : ℕ | q.Prime ∧ q ∣ p*r}={p,r} := by
    ext q; refine ⟨fun h ↦ ?_,fun h ↦ ?_⟩
    · exact (h.1.dvd_mul.mp h.2).imp ((Nat.prime_dvd_prime_iff_eq h.1 hp).mp)
        ((Nat.prime_dvd_prime_iff_eq h.1 hr).mp)
    · rcases h with h|h
      · subst q; exact ⟨hp,dvd_mul_right ..⟩
      · obtain rfl := Set.mem_singleton_iff.mp h; exact ⟨hr,dvd_mul_left ..⟩
  exact ⟨one 3 (by decide),one 7 (by decide),one 43 (by decide),
    two 13 139 (by norm_num) (by norm_num),
    two 53 443 (by norm_num) (by norm_num),two 5 248867 (by norm_num) (by norm_num),
    two 5 50207 (by norm_num) (by norm_num)⟩

end MetaMathlibExt
