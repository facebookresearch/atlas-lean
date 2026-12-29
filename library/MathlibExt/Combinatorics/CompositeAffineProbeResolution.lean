/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-!
# Resolution of two probes of a modular affine table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65. Vadhan uses labelled affine evaluations
over a field. The composite-modulus slope ambiguity and exact additional-query criterion are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CompositeAffineProbeResolution

/-- **Anchored modular affine address.** The base address $b$ refers to the key
at offset zero. Evaluating another key adds its offset times the slope and reduces modulo
the number of slots. No inverse for the key spacing is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65. Vadhan gives the affine hash family over a
finite field. Here the address arithmetic takes place modulo a possibly composite integer. -/
def address (m a b t : ℕ) := (b+a*t)%m

/-- **Resolution from two probes over a composite modulus.** Fix a positive table
size $m$ and the spacing $d$ between the labelled probes. Put $g=\gcd(m,d)$ and $L=m/g$.
A seed matches another on both reports exactly when their intercepts agree modulo $m$ and
their slopes agree modulo $L$. The full response at offset $t$ is forced by those two
reports for every seed if and only if $g$ divides $t$. Outside this progression the two
slopes $0,L$ with zero intercept already give equal old reports and different new reports.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65. Vadhan uses two distinct labelled field
evaluations to identify an affine function. This modular probe criterion and its ambiguity
witness are proved here. -/
theorem resolve (m d : ℕ) (hm : 0 < m) :
    let g := m.gcd d; let L := m/g
    let same := fun a b c e ↦ address m a b 0=address m c e 0 ∧ address m a b d=address m c e d
    (∀ a b c e,same a b c e ↔ b ≡ e [MOD m] ∧ a ≡ c [MOD L]) ∧
      (∀ t,(∀ a b c e,same a b c e → address m a b t=address m c e t) ↔ g ∣ t) ∧
      (same 0 0 L 0 ∧ ∀ t,¬g ∣ t → address m 0 0 t≠address m L 0 t) := by
  intro g L same
  have gm : g ∣ m := Nat.gcd_dvd_left ..
  have gd : g ∣ d := Nat.gcd_dvd_right ..
  have product : L*g=m := Nat.div_mul_cancel gm
  have lp : 0<L := by
    apply Nat.pos_of_ne_zero; intro z
    have bad : 0=m := by simpa only [z,zero_mul] using product
    exact hm.ne' bad.symm
  have lift {a c t : ℕ} (ac : a ≡ c [MOD L]) (gt : g ∣ t) : a*t ≡ c*t [MOD m] := by
    obtain ⟨k,rfl⟩ := gt; have mult := ac.mul_right' g; rw [product] at mult
    simpa only [← Nat.mul_assoc] using mult.mul_right k
  have both a b c e : same a b c e ↔ b ≡ e [MOD m] ∧ a ≡ c [MOD L] := by
    constructor
    · rintro ⟨z,val⟩; have intercept : b ≡ e [MOD m] := by simpa [address,Nat.ModEq] using z
      change b+a*d ≡ e+c*d [MOD m] at val
      exact ⟨intercept,(intercept.add_left_cancel val).cancel_right_div_gcd hm⟩
    · rintro ⟨be,ac⟩; exact ⟨by simpa [address,Nat.ModEq] using be,be.add (lift ac gd)⟩
  have seed : same 0 0 L 0 := (both ..).mpr ⟨Nat.ModEq.rfl,by simp [Nat.ModEq]⟩
  have test t : address m 0 0 t=address m L 0 t ↔ g ∣ t := by
    change (0+0*t)%m=(0+L*t)%m ↔ _; simp only [Nat.zero_mul,Nat.zero_add,Nat.zero_mod]
    rw [eq_comm,Nat.dvd_iff_mod_eq_zero.symm,← product]; exact Nat.mul_dvd_mul_iff_left lp
  refine ⟨both,?_,⟨seed,fun t bad eq ↦ bad ((test t).mp eq)⟩⟩
  intro t; constructor
  · intro all; exact (test t).mp (all _ _ _ _ seed)
  · intro div a b c e agree; obtain ⟨be,ac⟩ := (both ..).mp agree
    exact be.add (lift ac div)

end MathlibExt.Combinatorics.CompositeAffineProbeResolution
