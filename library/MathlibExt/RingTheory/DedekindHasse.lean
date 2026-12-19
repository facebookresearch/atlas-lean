/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Span

import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# The Dedekind–Hasse criterion for principal ideal domains

An integral domain is a principal ideal domain if and only if it admits a natural-valued
Dedekind–Hasse function. One direction minimizes the function on nonzero elements of an ideal.
The other uses one plus the number of irreducible factors, counted with multiplicity, on nonzero
elements, and the value zero at zero.

## References

* Franz Lemmermeyer, *The Euclidean algorithm in algebraic number fields*, Expo. Math. 13 (1995),
  385–416, [updated version of 14 February 2004](http://www.fen.bilkent.edu.tr/~franz/publ/survey.pdf),
  §2, condition (1) and Proposition 2.4 (p. 6 of the updated version).
-/

public section

namespace MathlibExt.RingTheory

open UniqueFactorizationMonoid

/-- **Dedekind–Hasse criterion.** An integral domain `R` is a principal ideal domain if and only
if there is a function `f : R → ℕ` that vanishes exactly at zero and, for every nonzero `a` and `b`
with `b ∤ a`, admits coefficients `l` and `m` with `0 < f (l * a - m * b) < f b`.
No division step is required when either argument is zero or when `b ∣ a`.
See Lemmermeyer, *The Euclidean algorithm in algebraic number fields*, Proposition 2.4. -/
theorem isPrincipalIdealRing_iff_exists_dedekindHasseNorm (R : Type*) [CommRing R] [IsDomain R] :
    IsPrincipalIdealRing R ↔ ∃ f : R → ℕ, (∀ a, f a = 0 ↔ a = 0) ∧
      ∀ a b, a ≠ 0 → b ≠ 0 → ¬ b ∣ a →
        ∃ l m, 0 < f (l * a - m * b) ∧ f (l * a - m * b) < f b := by
  classical
  constructor
  · intro hR
    let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)
    let f (a : R) := if a = 0 then 0 else (normalizedFactors a).card + 1
    refine ⟨f, fun a => by by_cases ha : a = 0 <;> simp [f, ha], ?_⟩
    intro a b ha hb hba
    let I : Ideal R := Ideal.span {a, b}
    let d := Submodule.IsPrincipal.generator I
    have hdI : Ideal.span {d} = I := Ideal.span_singleton_generator I
    have hda : d ∣ a := by
      apply Ideal.mem_span_singleton.mp
      rw [hdI]
      exact Ideal.subset_span (by simp)
    have hdb : d ∣ b := by
      apply Ideal.mem_span_singleton.mp
      rw [hdI]
      exact Ideal.subset_span (by simp)
    have hd : d ≠ 0 := fun he => hb (zero_dvd_iff.mp (he ▸ hdb))
    have hbd : ¬ b ∣ d := fun h => hba (h.trans hda)
    have hfac := (dvdNotUnit_iff_normalizedFactors_lt_normalizedFactors hd hb).mp
      (dvdNotUnit_of_dvd_of_not_dvd hdb hbd)
    have hdmem : d ∈ Ideal.span ({a, b} : Set R) := Submodule.IsPrincipal.generator_mem I
    obtain ⟨l, m, hlm⟩ := Ideal.mem_span_pair.mp hdmem
    have heq : l * a - (-m) * b = d := by simpa [sub_neg_eq_add] using hlm
    refine ⟨l, -m, ?_⟩
    rw [heq]
    simpa [f, hd, hb] using Multiset.card_lt_card hfac
  · rintro ⟨f, hf, hdecrease⟩
    refine ⟨fun I => ?_⟩
    by_cases hI : I = ⊥
    · subst I
      infer_instance
    have hnonzero : ∃ b ∈ I, b ≠ 0 := by
      by_contra! h
      exact hI (le_antisymm (fun x hx => by simpa using h x hx) bot_le)
    have hex : ∃ n, ∃ b ∈ I, b ≠ 0 ∧ f b = n := by
      obtain ⟨b, hbI, hb⟩ := hnonzero
      exact ⟨f b, b, hbI, hb, rfl⟩
    obtain ⟨b, hbI, hb, hmin⟩ := Nat.find_spec hex
    have hdiv (a : R) (haI : a ∈ I) : b ∣ a := by
      by_contra hab
      have ha : a ≠ 0 := fun he => hab (he ▸ dvd_zero b)
      obtain ⟨l, m, hpos, hlt⟩ := hdecrease a b ha hb hab
      have hmem : l * a - m * b ∈ I := I.sub_mem (I.mul_mem_left l haI) (I.mul_mem_left m hbI)
      have hne : l * a - m * b ≠ 0 := fun he => hpos.ne' ((hf _).mpr he)
      exact (not_lt_of_ge (Nat.find_min' hex ⟨_, hmem, hne, rfl⟩)) (hmin ▸ hlt)
    refine ⟨⟨b, ?_⟩⟩
    change I = Ideal.span {b}
    exact le_antisymm (fun _ ha => Ideal.mem_span_singleton.mpr (hdiv _ ha))
      (Ideal.span_le.mpr (by simpa using hbI))

end MathlibExt.RingTheory
