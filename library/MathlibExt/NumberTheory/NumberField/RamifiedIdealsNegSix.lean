/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Factor the ideal of six into nonprincipal primes in ℤ[√−6]

## References

* W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf), November 14, 2012, §3.1, Example 3.1.13, equation (3.1.1), p. 47, and §7.3, Example 7.3.4, p. 85.
-/

namespace Zsqrtd

private abbrev R := ℤ√(-6)
private abbrev t : R := sqrtd
private abbrev ram (p : ℕ) := Ideal.span ({(p : R),t} : Set R)
private abbrev prin (z : R) := Ideal.span ({z} : Set R)

private lemma prime_ram (p : ℕ) [Fact p.Prime]
    (h : (0 : ZMod p) * (0 : ZMod p) = ((-6 : ℤ) : ZMod p)) :
    (ram p).IsPrime := by
  let f : R →+* ZMod p := lift ⟨0,h⟩
  suffices e : ram p = RingHom.ker f by rw [e]; exact RingHom.ker_isPrime _
  apply le_antisymm
  · apply Ideal.span_le.mpr; intro z hz
    rcases hz with (rfl | hz)
    · change f (p : R) = 0; simp
    · obtain rfl := Set.mem_singleton_iff.mp hz
      change f t = 0
      simp [f,t,sqrtd,Zsqrtd.lift_apply_apply]
  · rintro ⟨a,b⟩ hz
    change (a : ZMod p) + b*0 = 0 at hz
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (show (a : ZMod p) = 0 by simpa using hz)
    exact Ideal.mem_span_pair.mpr ⟨(k : R),(b : R),by ext <;> simp [t,sqrtd]; linarith⟩

private lemma generator_mem (p : ℕ) : (p : R) ∈ ram p ∧ t ∈ ram p :=
  ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩

private lemma square_le (p : ℕ) (h : (p : R) ∣ t * t) : ram p ^ 2 ≤ prin (p : R) := by
  rw [pow_two,Ideal.span_pair_mul_span_pair]; apply Ideal.span_le.mpr
  intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> apply Ideal.mem_span_singleton.mpr
  · exact dvd_mul_right _ _
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _
  · exact h

private lemma not_principal {p : ℕ} (hp : p = 2 ∨ p = 3) (hprime : (ram p).IsPrime) :
    ¬(ram p).IsPrincipal := by
  rintro ⟨⟨g,hg⟩⟩
  have hs : ram p = prin g := hg
  obtain ⟨hd,ht⟩ := generator_mem p; rw [hs,Ideal.mem_span_singleton] at hd ht
  have nd {w : R} (hw : g ∣ w) : g.norm.natAbs ∣ w.norm.natAbs := by
    obtain ⟨v,rfl⟩ := hw; rw [norm_mul, Int.natAbs_mul]; exact dvd_mul_right _ _
  have h₁ := nd hd; have h₂ := nd ht
  have hnu : g.norm.natAbs ≠ 1 := fun e ↦ hprime.ne_top
    (hs.trans (Ideal.span_singleton_eq_top.mpr (norm_eq_one_iff.mp e)))
  have hg' : g.norm.natAbs = p := by
    rcases hp with rfl | rfl
    · change g.norm.natAbs ∣ 4 at h₁; change g.norm.natAbs ∣ 6 at h₂
      have hh := Nat.dvd_gcd h₁ h₂; exact (Nat.dvd_prime Nat.prime_two).mp hh |>.resolve_left hnu
    · change g.norm.natAbs ∣ 9 at h₁; change g.norm.natAbs ∣ 6 at h₂
      have hh := Nat.dvd_gcd h₁ h₂; exact (Nat.dvd_prime Nat.prime_three).mp hh |>.resolve_left hnu
  have hg₀ := norm_nonneg (by decide : (-6 : ℤ) ≤ 0) g
  have e : g.re*g.re+6*g.im*g.im = (p : ℤ) := by
    have he := congrArg (fun n : ℕ ↦ (n : ℤ)) hg'
    rw [Int.natAbs_of_nonneg hg₀] at he; simpa [norm_def] using he
  have im : g.im = 0 := by
    by_contra! h
    have hpos : 1 ≤ g.im ^ 2 := by have h₀ := sq_pos_of_ne_zero h; omega
    rcases hp with rfl | rfl <;> norm_num at e <;> nlinarith [sq_nonneg g.re]
  rw [im] at e
  have sq (x : ZMod 4) : x*x ≠ 2 ∧ x*x ≠ 3 := by revert x; decide +kernel
  rcases hp with rfl | rfl
  · apply (sq g.re).1; exact_mod_cast congrArg (fun n : ℤ ↦ (n : ZMod 4))
      (by simpa using e : g.re*g.re = 2)
  · apply (sq g.re).2; exact_mod_cast congrArg (fun n : ℤ ↦ (n : ZMod 4))
      (by simpa using e : g.re*g.re = 3)

/-- **The ramified ideals over two and three in $\mathbb Z[\sqrt{-6}]$.** Both are
nonprincipal primes. Their squares give $(2),(3)$ and their product is $(\sqrt{-6})$;
hence $(6)$ factors with exponent two at each.

Source: W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf), November 14, 2012, §3.1, Example 3.1.13, equation (3.1.1), p. 47, and §7.3, Example 7.3.4, p. 85. -/
public theorem factor_six_ramified_nonprincipal :
    let u : ℤ√(-6) := sqrtd
    let P := Ideal.span ({2,u} : Set (ℤ√(-6)))
    let Q := Ideal.span ({3,u} : Set (ℤ√(-6)))
    P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧ ¬P.IsPrincipal ∧ ¬Q.IsPrincipal ∧
      P^2 = Ideal.span {2} ∧ Q^2 = Ideal.span {3} ∧ P*Q = Ideal.span {u} ∧
      Ideal.span ({6} : Set (ℤ√(-6))) = P^2*Q^2 := by
  change (ram 2).IsPrime ∧ (ram 3).IsPrime ∧ _
  have hP := prime_ram 2 (by decide +kernel); have hQ := prime_ram 3 (by decide +kernel)
  obtain ⟨p,pt⟩ := generator_mem 2; obtain ⟨q,qt⟩ := generator_mem 3
  have h₂ : ram 2 ^ 2 = prin 2 := by
    apply le_antisymm (square_le 2 ⟨-3,by decide⟩); apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [pow_two]; have a := Ideal.mul_mem_mul p p; have b := Ideal.mul_mem_mul pt pt
    convert (ram 2 * ram 2).add_mem ((ram 2 * ram 2).add_mem a a) b using 1; decide
  have h₃ : ram 3 ^ 2 = prin 3 := by
    apply le_antisymm (square_le 3 ⟨-2,by decide⟩); apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [pow_two]
    convert (ram 3 * ram 3).add_mem (Ideal.mul_mem_mul q q) (Ideal.mul_mem_mul qt qt) using 1
    decide
  have neq : ram 2 ≠ ram 3 := by
    intro eq; have h := h₂.symm.trans ((congrArg (· ^ 2) eq).trans h₃)
    obtain ⟨z,hz⟩ := Ideal.span_singleton_le_span_singleton.mp h.le
    have hh := congrArg Zsqrtd.re hz; change 2 = 3*z.re+_ at hh; simp at hh; omega
  have hprod : ram 2 * ram 3 = prin t := by
    apply le_antisymm
    · rw [Ideal.span_pair_mul_span_pair]; apply Ideal.span_le.mpr
      intro z hz; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> apply Ideal.mem_span_singleton.mpr
      · exact ⟨-t,by decide⟩
      · exact dvd_mul_left _ _
      · exact dvd_mul_right _ _
      · exact dvd_mul_right _ _
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      convert (ram 2 * ram 3).sub_mem (Ideal.mul_mem_mul pt q) (Ideal.mul_mem_mul p qt)
        using 1; decide
  refine ⟨hP,hQ,neq,not_principal (.inl rfl) hP,not_principal (.inr rfl) hQ,h₂,h₃,hprod,?_⟩
  change prin 6 = ram 2 ^ 2 * ram 3 ^ 2
  rw [h₂,h₃,Ideal.span_singleton_mul_span_singleton]; rfl

end Zsqrtd
