/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.RingTheory.Radical.Basic

/-!
# Nilpotents in a number field's integer ring modulo a prime

## References
* Robert B. Ash, [*A Course in Algebraic Number Theory*, Chapter 4](https://web.archive.org/web/20210506215600id_/https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter4.pdf),
  §4.2, problem 1, p. 6 and [worked solution](https://web.archive.org/web/20210715201405id_/https://faculty.math.illinois.edu/~r-ash/Ant/AntSolutions.pdf), p. 5.
-/

namespace MetaMathlibExt
open NumberField Ideal
private lemma ideal_rad {R : Type*} [CommRing R] [IsDedekindDomain R] (I : Ideal R) :
    I.IsRadical ↔ _root_.IsRadical I := by
  constructor
  · intro h n J hd; apply dvd_iff_le.mpr; intro x hx
    exact h ⟨n, dvd_iff_le.mp hd (Ideal.pow_mem_pow hx n)⟩
  · intro h; apply (Ideal.isRadical_iff_pow_one_lt 2 (by decide)).mpr; intro x hx
    apply (span_singleton_le_iff_mem I).mp; apply dvd_iff_le.mp
    apply h 2; rw [span_singleton_pow, dvd_iff_le]; exact (span_singleton_le_iff_mem I).mpr hx

/-- **A rational prime ramifies exactly when reduction modulo it has a nonzero nilpotent.**
Let $K$ be a number field with ring of integers $B$, and let $p$ be a rational prime.
A nonzero prime ideal of $B$ occurs at least twice in the factorization of $pB$ if and
only if there is a nonzero element of $B/pB$ some positive power of which is zero.

Source: R. B. Ash, [*A Course in Algebraic Number Theory*, Chapter 4](https://web.archive.org/web/20210506215600id_/https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter4.pdf),
§4.2, problem 1, p. 6 and [worked solution](https://web.archive.org/web/20210715201405id_/https://faculty.math.illinois.edu/~r-ash/Ant/AntSolutions.pdf), p. 5. -/
public theorem number_field_ramified_iff_nilpotent_mod_prime (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) :
    let I : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
    (∃ P : Ideal (𝓞 K), P ≠ ⊥ ∧ P.IsPrime ∧ P ^ 2 ∣ I) ↔
      ∃ x : 𝓞 K ⧸ I, x ≠ 0 ∧ IsNilpotent x := by
  classical
  let I : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hI : I ≠ 0 := by
    simpa [I, Ideal.zero_eq_bot] using Nat.cast_ne_zero (R := 𝓞 K).mpr hp.ne_zero
  have H : IsReduced (𝓞 K ⧸ I) ↔ ∀ P : Ideal (𝓞 K), Irreducible P → ¬ P * P ∣ I := by
    rw [← Ideal.isRadical_iff_quotient_reduced, ideal_rad, isRadical_iff_squarefree_of_ne_zero hI,
      squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hI]
  have N : (∃ x : 𝓞 K ⧸ I, x ≠ 0 ∧ IsNilpotent x) ↔ ¬ IsReduced (𝓞 K ⧸ I) := by
    rw [isReduced_iff]; push Not; simp only [and_comm]
  change (∃ P : Ideal (𝓞 K), P ≠ ⊥ ∧ P.IsPrime ∧ P ^ 2 ∣ I) ↔
    ∃ x : 𝓞 K ⧸ I, x ≠ 0 ∧ IsNilpotent x
  rw [N,H]; push Not; constructor
  · rintro ⟨P,hp0,hP,hd⟩
    exact ⟨P,(Ideal.prime_of_isPrime hp0 hP).irreducible,by simpa [sq] using hd⟩
  · rintro ⟨P,hP,hd⟩; exact ⟨P,hP.ne_zero,Ideal.isPrime_of_prime hP.prime,by simpa [sq] using hd⟩

end MetaMathlibExt
