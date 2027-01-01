/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.PrimeReduction
public import MathlibExt.NumberTheory.DirichletCharacter.Quadratic
import MathlibExt.NumberTheory.QuadraticForms.SplitPrimeClassNumberBound

/-!
# Inertness of the small primes

The Kronecker symbol includes the prime two, where the ordinary Legendre symbol is not the
splitting criterion.
-/

namespace MetaMathlibExt.StarkHeegner

open NumberField

/-- **Small primes are inert.** Let $d>11$ be squarefree and suppose that a quadratic number
field containing $\sqrt{-d}$ has class number one. For every prime $q<(d+1)/4$, the Kronecker
symbol $\left(\frac{-d}{q}\right)$ equals $-1$.

Source: [J. Booher, *Modular curves and the class number one problem* (§1,
Proposition 2)][booher2014classone]. -/
public theorem small_prime_inert {d q : ℕ} {K : Type*} [Field K] [NumberField K]
    (hd : 11 < d) (hs : Squarefree d) (hdeg : Module.finrank ℚ K = 2) {x : K}
    (hx : x ^ 2 = -(d : K)) (hc : classNumber K = 1) (hq : q.Prime) (hlt : 4 * q < d + 1) :
    kroneckerSym (-(d : ℤ)) q = -1 := by
  obtain ⟨hp, hr, -⟩ := prime_and_residue hd hs hdeg hx hc
  have h4 : d % 4 = 3 := by omega
  have hcount := (classNumber_eq_reduced_count (by omega) hs hdeg hx).symm.trans hc
  rw [ite_eq_left h4] at hcount
  have hn : kroneckerSym (-(d : ℤ)) q ≠ 1 := by
    intro he
    have hbound :=
      natAbs_le_four_mul_pow_gaussClassNumber_of_neg_of_emod_four_of_prime_of_kroneckerSym_eq_one
        (by omega : -(d : ℤ) < 0) (Or.inr (by omega)) hq he
    simp [hcount] at hbound
    omega
  rcases eq_or_ne q 2 with rfl | hodd
  · rw [kroneckerSym_two]
    delta kroneckerAtTwo
    split_ifs <;> omega
  · have qPrime : Fact q.Prime := ⟨hq⟩
    have hsym : kroneckerSym (-(d : ℤ)) q = legendreSym q (-(d : ℤ)) := by
      simp [kroneckerSym_prime _ _ hq, kroneckerAtPrime, hodd, hq]
    have hdiv : ¬q ∣ d := fun h ↦ by
      have he := (Nat.dvd_prime hp).mp h
      have hge := hq.two_le
      omega
    have hz : ((-(d : ℤ) : ℤ) : ZMod q) ≠ 0 := by
      simpa [ZMod.natCast_eq_zero_iff] using hdiv
    rw [hsym] at hn ⊢
    exact (legendreSym.eq_neg_one_iff_not_one q hz).mpr hn

end MetaMathlibExt.StarkHeegner
