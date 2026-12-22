/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Classify prime divisors and ramification in Eisenstein quadratic values

## References

* M. C. Relyea, [*On finite fields and higher reciprocity*](https://arxiv.org/pdf/2407.03559), v3, §3, Theorem 3.4, pp. 30–31.
-/

namespace Int

private lemma split_factor {p : ℕ} [Fact p.Prime] (hp : p ≠ 3) {x y : ℤ} (hxy : IsCoprime x y)
    (h : (p : ℤ) ∣ x ^ 2 + x * y + y ^ 2) : p % 3 = 1 := by
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
  push_cast at he
  have hy : (y : ZMod p) ≠ 0 := by
    intro hy; rw [hy] at he
    have hx : (x : ZMod p) = 0 := by simpa using he
    obtain ⟨a,b,hab⟩ := hxy
    have H := congrArg (fun t : ℤ ↦ (t : ZMod p)) hab
    simp [hx,hy] at H
  let u : ZMod p := x / y
  have hu : u^2+u+1 = 0 := by dsimp [u]; field_simp; linear_combination he
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 3 p).not.mpr (fun h ↦ hp
      ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp h))
  have hne : u ≠ 1 := by intro H; apply h3; rw [H] at hu; linear_combination hu
  have hone : u^3 = 1 := by linear_combination (u-1)*hu
  have hz : u ≠ 0 := by rintro H; rw [H] at hone; simp at hone
  have ho := orderOf_eq_prime hone hne
  have H := ZMod.orderOf_dvd_card_sub_one hz
  rw [ho] at H; have := (Fact.out : p.Prime).one_lt; omega

/-- **The primes dividing Eisenstein quadratic values.** A prime $p$ divides $x^2+x+1$ for
some integer $x$ exactly when $p=3$ or $p\equiv1\pmod3$. More generally, every prime dividing
$x^2+xy+y^2$ for coprime integers $x,y$ belongs to the same list.

Source: M. C. Relyea, [*On finite fields and higher reciprocity*](https://arxiv.org/pdf/2407.03559),
v3, §3, Theorem 3.4, pp. 30–31, for splitting in the Eisenstein integers. The integer-value criteria
are derived here from the nonidentity cube roots of unity. -/
public theorem primes_dividing_eisenstein_values {p : ℕ} (hp : p.Prime) :
    ((∃ x : ℤ, (p : ℤ) ∣ x ^ 2 + x + 1) ↔ p = 3 ∨ p % 3 = 1) ∧
      ∀ x y : ℤ, IsCoprime x y → (p : ℤ) ∣ x ^ 2 + x * y + y ^ 2 → p = 3 ∨ p % 3 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have H (x y : ℤ) (hxy : IsCoprime x y) (h : (p : ℤ) ∣ x^2+x * y+y^2) : p = 3 ∨ p%3 = 1 :=
    or_iff_not_imp_left.mpr (fun hn ↦ split_factor hn hxy h)
  refine ⟨⟨fun ⟨x,hx⟩ ↦ H x 1 ⟨0,1,by ring⟩ (by simpa using hx), ?_⟩, H⟩
  rintro (rfl | h)
  · exact ⟨1,by decide⟩
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := (ZMod p)ˣ) 3 (by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]; have := hp.one_lt; omega)
  have ⟨ho,hn⟩ := orderOf_eq_prime_iff.mp hu
  have he : (u.val-1)*(u.val^2+u.val+1) = 0 := by
    have H : u.val^3 = 1 := congrArg Units.val ho
    linear_combination H
  refine ⟨u.val.val, (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_⟩
  push_cast; rw [ZMod.natCast_zmod_val]; exact (mul_eq_zero.mp he).resolve_left
    (sub_ne_zero.mpr (fun h ↦ hn (Units.ext h)))

/-- **The factor three in the Eisenstein norm.** For coprime integers $x,y$, the prime $3$
divides $x^2+xy+y^2$ precisely when $x\equiv y\pmod3$, and $9$ never divides the value.

Source: M. C. Relyea, [*On finite fields and higher reciprocity*](https://arxiv.org/pdf/2407.03559),
v3, §3, Theorem 3.4(3), pp. 30–31, for the ramification of $3$; the criterion $x\equiv y\pmod 3$ and
$9\nmid$ are derived here on the integer coordinates. -/
public theorem three_dvd_eisenstein_value {x y : ℤ} (hxy : IsCoprime x y) :
    (3 ∣ x ^ 2 + x * y + y ^ 2 ↔ x ≡ y [ZMOD 3]) ∧ ¬9 ∣ x ^ 2 + x * y + y ^ 2 := by
  have h (a b : ℤ) : 3 ∣ a^2 + a*b + b^2 ↔ a ≡ b [ZMOD 3] := by
    change ((3 : ℕ) : ℤ) ∣ _ ↔ a ≡ b [ZMOD ((3 : ℕ) : ℤ)]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ 3, ← ZMod.intCast_eq_intCast_iff _ _ 3]; push_cast
    exact (by decide : ∀ a b : ZMod 3, a^2 + a*b + b^2 = 0 ↔ a = b) _ _
  refine ⟨h x y, ?_⟩
  intro H
  have h3 := (h x y).mp ((by decide : (3 : ℤ) ∣ 9).trans H)
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h3
  obtain ⟨v,hv⟩ := H
  have hy : 3 ∣ y^2 := by
    refine ⟨v + k*y - k^2, ?_⟩
    have hx : x = y-3*k := by linarith
    rw [hx] at hv; nlinarith
  have hyd : (3 : ℤ) ∣ y := Int.prime_three.dvd_of_dvd_pow hy
  have hxd : (3 : ℤ) ∣ x := by obtain ⟨z,hz⟩ := hyd; exact ⟨z-k,by linarith⟩
  exact (by decide : ¬(3 : ℤ) ∣ 1)
    (Int.gcd_eq_one_iff.mp (Int.isCoprime_iff_gcd_eq_one.mp hxy) _ hxd hyd)

end Int
