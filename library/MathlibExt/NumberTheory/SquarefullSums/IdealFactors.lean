/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.ImaginaryPrimeBasis
public import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Two choices of ideal factor above a rational prime

A split prime gives two possible factors. Repeating the only prime ideal
in the other cases gives a uniform pair of choices for upper bounds.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open NumberField

instance (p q : ℕ) : Decidable (Split p q) := by
  unfold Split
  infer_instance

variable {p q : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

/-- The norm of each local factor for the field of discriminant −4p.
For prime p and prime q, the norm is q² in the inert case and q otherwise. -/
def localNorm (p q : ℕ) : ℕ :=
  if Split p q ∨ q = 2 ∨ q = p then q else q ^ 2

/-- The local norm formula is at least q for every natural q. -/
theorem le_localNorm (p q : ℕ) : q ≤ localNorm p q := by
  unfold localNorm
  split
  · exact le_rfl
  · exact Nat.le_self_pow (by decide : 2 ≠ 0) q

namespace Imaginary

variable (E : Imaginary p K)

/-- For a prime q and a quadratic field `E` of discriminant −4p with p prime,
select a prime ideal above q. The Boolean chooses between the two orientations
when q splits. For a nonprime q this returns (q). -/
def factor (q : ℕ) (b : Bool) : Ideal (𝓞 K) :=
  if Split p q then
    if b then ((E.pair q).1 : Ideal (𝓞 K)) else ((E.pair q).2 : Ideal (𝓞 K))
  else if h : q.Prime ∧ (q = 2 ∨ q = p) then (E.ramified h.1 h.2).choose
  else Ideal.span {(q : 𝓞 K)}

/-- For primes p and q and coordinates `E` of discriminant −4p, either choice
of factor above q has the prescribed local norm. -/
theorem norm_factor (hq : q.Prime) (b : Bool) :
    Ideal.absNorm (E.factor q b) = localNorm p q := by
  unfold factor localNorm
  by_cases hs : Split p q
  · rw [ite_eq_left hs, ite_eq_left (Or.inl hs)]
    cases b
    · exact (E.pair_spec hs).2.2
    · exact (E.pair_spec hs).2.1
  rw [ite_eq_right hs]
  by_cases hr : q = 2 ∨ q = p
  · rw [dite_eq_left ⟨hq, hr⟩, ite_eq_left (Or.inr hr)]
    exact (E.ramified hq hr).choose_spec.2.2
  rw [dite_eq_right (fun h => hr h.2), ite_eq_right (not_or.mpr ⟨hs, hr⟩)]
  exact (E.inert hq (fun h => hr (.inl h)) (fun h => hr (.inr h)) hs).2

/-- For p prime and q different from 2 and p with `¬Split p q`, both choices of
factor in `E` are the rational ideal (q). -/
theorem factor_inert (h2 : q ≠ 2) (hp : q ≠ p) (hs : ¬Split p q) (b : Bool) :
    E.factor q b = Ideal.span {(q : 𝓞 K)} := by
  simp [factor, hs, h2, hp]

/-- For p prime and q split in `E`, the two factors are the entries of `pair`. -/
theorem factor_split (hs : Split p q) (b : Bool) :
    E.factor q b =
      ((if b then (E.pair q).1 else (E.pair q).2 : away p (𝓞 K)) : Ideal (𝓞 K)) := by
  cases b <;> simp [factor, hs]

private theorem prime_factor (hq : q.Prime) (b : Bool) : Prime (E.factor q b) := by
  have h0 : E.factor q b ≠ ⊥ := by
    rw [Ne, ← Ideal.absNorm_eq_zero_iff, E.norm_factor hq]
    exact (hq.pos.trans_le (le_localNorm p q)).ne'
  apply Ideal.prime_of_isPrime h0
  by_cases hs : Split p q ∨ q = 2 ∨ q = p
  · apply Ideal.isPrime_of_irreducible_absNorm
    rw [E.norm_factor hq, localNorm, ite_eq_left hs]
    exact hq.prime.irreducible
  obtain ⟨hn, hr⟩ := not_or.mp hs
  obtain ⟨h2, hp⟩ := not_or.mp hr
  rw [E.factor_inert h2 hp hn]
  exact (E.inert hq h2 hp hn).1

private theorem factors_cover (hq : q.Prime) {I : Ideal (𝓞 K)} (hi : Prime I)
    (hd : I ∣ Ideal.span {(q : 𝓞 K)}) : ∃ b, I = E.factor q b := by
  suffices ∃ b, I ∣ E.factor q b by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, associated_iff_eq.mp (hi.associated_of_dvd (E.prime_factor hq b) hb)⟩
  by_cases hs : Split p q
  · rw [← (E.pair_spec hs).1, Submonoid.coe_mul] at hd
    rcases hi.dvd_or_dvd hd with h | h
    · exact ⟨true, by rw [E.factor_split hs]; exact h⟩
    · exact ⟨false, by rw [E.factor_split hs]; exact h⟩
  refine ⟨true, ?_⟩
  rw [factor, ite_eq_right hs]
  by_cases hr : q = 2 ∨ q = p
  · rw [dite_eq_left ⟨hq, hr⟩]
    rw [(E.ramified hq hr).choose_spec.2.1] at hd
    exact hi.dvd_of_dvd_pow hd
  rwa [dite_eq_right (fun h => hr h.2)]

include E in
/-- Induct on the prime ideal factors of a nonzero ideal I in `E`, where p is
prime. It suffices to check the unit ideal, products, and the two local choices
at each prime dividing the absolute norm of I. -/
theorem factor_induction (I : Ideal (𝓞 K)) (hI : I ≠ 0) {C : Ideal (𝓞 K) → Prop}
    (one : C 1) (mul : ∀ A B, C A → C B → C (A * B))
    (step : ∀ q : ℕ, q.Prime → q ∣ Ideal.absNorm I → ∀ b, C (E.factor q b)) : C I := by
  suffices ∀ A : Ideal (𝓞 K), A ∣ I → C A from this I dvd_rfl
  intro A
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun hd => (hI (zero_dvd_iff.mp hd)).elim
  | h₂ A ha => rw [isUnit_iff_eq_one.mp ha]; exact fun _ => one
  | h₃ A P _ hp ih =>
    intro hd
    refine mul P A ?_ (ih (dvd_of_mul_left_dvd hd))
    have := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
    obtain ⟨q, n, hn, hqP, hq, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have hqi : q ∣ Ideal.absNorm I := by
      have hpi := map_dvd Ideal.absNorm (dvd_of_mul_right_dvd hd)
      rw [hnorm] at hpi
      exact (dvd_pow_self q hn.ne').trans hpi
    obtain ⟨b, hb⟩ := E.factors_cover hq hp
      (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hqP))
    rw [hb]
    exact step q hq hqi b

end Imaginary

end MathlibExt.NumberTheory.SquarefullSums
