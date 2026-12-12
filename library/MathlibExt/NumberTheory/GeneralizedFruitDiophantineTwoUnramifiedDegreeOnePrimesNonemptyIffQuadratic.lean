/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedFruitDiophantine
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import MathlibExt.NumberTheory.DirichletCharacter.Quadratic
import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers

/-! # Unramified degree-one primes above two in quadratic fields

Let `t ≠ 1` be a squarefree integer and `K` a number field of degree `2` over `ℚ` containing
an element `α` with `α ^ 2 = t`. The set `MetaMathlibExt.twoUnramifiedDegreeOnePrimes K` of
prime ideals of `𝓞 K` above `2` with ramification index `1` and inertia degree `1` is
nonempty if and only if `t ≡ 1 mod 8`
(`MetaMathlibExt.twoUnramifiedDegreeOnePrimes_nonempty_iff_quadratic`).

The discriminant of `K` is `t` when `t ≡ 1 mod 4` and `4 * t` otherwise
(`NumberField.discr_eq_of_sq_eq`); the Kronecker symbol of the discriminant at `2` determines
the decomposition of `2` in `𝓞 K` (`NumberField.primeDecomposition_kroneckerSym_discr`). It
is `1` exactly when `t ≡ 1 mod 8`, in which case `2` splits into two distinct primes of norm
`2`, and is `0` or `-1` otherwise, in which case `2` ramifies or is inert, so no prime above
`2` can have ramification index and inertia degree one.

Source: Satyabrat Sahoo and Shanta Laishram, *Generalized Fruit Diophantine Equation over
Number Fields*, INTEGERS 26 (2026), Article A21, Corollary 1 (`integers-2026-A21-cor-1`).
-/

namespace MetaMathlibExt

@[expose] public section

open NumberField

/-- The Kronecker symbol at two takes only the values `0`, `1` and `-1`. -/
private theorem kroneckerSym_two_cases (D : ℤ) :
    kroneckerSym D 2 = 0 ∨ kroneckerSym D 2 = 1 ∨ kroneckerSym D 2 = -1 := by
  rw [kroneckerSym_two]
  unfold kroneckerAtTwo
  split_ifs <;> decide

/-- A Kronecker symbol of `1` at two forces its argument to be odd with residue `1` or `7`
modulo eight. -/
private theorem kroneckerAtTwo_eq_one (D : ℤ) (h1 : kroneckerAtTwo D = 1) :
    D % 2 ≠ 0 ∧ (D % 8 = 1 ∨ D % 8 = 7) := by
  unfold kroneckerAtTwo at h1
  by_cases hodd : D % 2 = 0
  · rw [ite_eq_left hodd] at h1
    exact absurd h1 (by decide)
  · rw [ite_eq_right hodd] at h1
    by_cases h8 : D % 8 = 1 ∨ D % 8 = 7
    · rw [ite_eq_left h8] at h1
      exact ⟨hodd, h8⟩
    · rw [ite_eq_right h8] at h1
      exact absurd h1 (by decide)

/-- From `(D / 2) = 1` with `D` the discriminant of `ℚ(√t)`, conclude `t ≡ 1 mod 8`: an even
`D` gives symbol `0`, and `t % 8 = 7` contradicts `t % 4 = 1`. -/
private theorem modEq_one_of_kroneckerSym_two_eq_one (t D : ℤ)
    (hD : D = if t % 4 = 1 then t else 4 * t) (h1 : kroneckerSym D 2 = 1) :
    t ≡ 1 [ZMOD 8] := by
  rw [kroneckerSym_two] at h1
  obtain ⟨hodd, h8⟩ := kroneckerAtTwo_eq_one D h1
  rw [hD] at hodd h8
  by_cases h4 : t % 4 = 1
  · rw [ite_eq_left h4] at h8
    rw [Int.modEq_iff_dvd]
    rcases h8 with h8 | h8 <;> omega
  · rw [ite_eq_right h4] at hodd
    have h0 : (4 * t) % 2 = 0 := by omega
    exact absurd h0 hodd

/-- A prime in `T_K` has multiplicity one in the ideal `(2)`. -/
private theorem multiplicity_span_two_eq_one (K : Type*) [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) (hprime : P.IsPrime) (htwo : (2 : 𝓞 K) ∈ P)
    (he : P.ramificationIdx ℤ = 1) :
    multiplicity P (Ideal.span {(2 : 𝓞 K)}) = 1 := by
  have hP0 : P ≠ ⊥ := by
    intro hbot
    simp [hbot] at htwo
  have : P.IsPrime := hprime
  have hprime2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hLy : P.LiesOver (Ideal.span {(2 : ℤ)}) :=
    (Ideal.liesOver_span_iff hprime.ne_top hprime2).mpr (by simpa using htwo)
  have := hLy
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(2 : ℤ)}) =
      Ideal.span {(2 : 𝓞 K)} := by
    simp [Ideal.map_span]
  have hspan0 : Ideal.span {(2 : 𝓞 K)} ≠ ⊥ := by simp
  have he' := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
    (Ideal.span {(2 : ℤ)}) P (hmap ▸ hspan0)
  rw [hmap] at he'
  rw [← he']
  exact he

/-- A prime in `T_K` has absolute norm two. -/
private theorem absNorm_eq_two_of_mem (K : Type*) [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) (hprime : P.IsPrime) (htwo : (2 : 𝓞 K) ∈ P)
    (hf : P.inertiaDeg ℤ = 1) : P.absNorm = 2 := by
  have : P.IsPrime := hprime
  have hprime2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hLy : P.LiesOver (Ideal.span {(2 : ℤ)}) :=
    (Ideal.liesOver_span_iff hprime.ne_top hprime2).mpr (by simpa using htwo)
  have := hLy
  let : Infinite (𝓞 K) := Infinite.of_injective _ (Int.cast_injective (α := 𝓞 K))
  simpa [hf] using (Ideal.pow_inertiaDeg 2 P).symm

/-- **Unramified degree-one primes above $2$ in quadratic fields.** Let $t \ne 1$ be a squarefree
integer, and let $K$ be a number field of degree $2$ over $\mathbb{Q}$ that contains an element
$\alpha$ with $\alpha^2 = t$, so that $K = \mathbb{Q}(\sqrt{t})$. Then the set $T_K$ of prime
ideals of the ring of integers $\mathcal{O}_K$ above $2$ with ramification index $1$ and inertia
degree $1$ is nonempty if and only if $t \equiv 1 \pmod{8}$.

Source: Satyabrat Sahoo and Shanta Laishram, *Generalized Fruit Diophantine Equation over
Number Fields*, INTEGERS 26 (2026), Article A21, Corollary 1 (`integers-2026-A21-cor-1`). -/
public theorem twoUnramifiedDegreeOnePrimes_nonempty_iff_quadratic (t : ℤ)
    (ht : Squarefree t) (ht1 : t ≠ 1) (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (α : K) (hα : α ^ 2 = t) :
    (twoUnramifiedDegreeOnePrimes K).Nonempty ↔ t ≡ 1 [ZMOD 8] := by
  have hD : discr K = if t % 4 = 1 then t else 4 * t :=
    discr_eq_of_sq_eq hK hα ht ht1
  obtain ⟨hram, hsplit, hinert⟩ := primeDecomposition_kroneckerSym_discr hK Nat.prime_two
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨hprime, htwo, he, hf⟩ := (mem_twoUnramifiedDegreeOnePrimes P).mp hP
    have htri := kroneckerSym_two_cases (discr K)
    rcases htri with h0 | h1 | hneg
    · obtain ⟨J, -, hspan, -⟩ := hram h0
      exfalso
      have hP0 : P ≠ ⊥ := by
        intro hbot
        simp [hbot] at htwo
      have hpP : Prime P := Ideal.prime_of_isPrime hP0 hprime
      have hmult := multiplicity_span_two_eq_one K P hprime htwo he
      rw [Nat.cast_ofNat] at hspan
      rw [hspan, multiplicity_pow hpP] at hmult
      omega
    · exact modEq_one_of_kroneckerSym_two_eq_one t (discr K) hD h1
    · obtain ⟨hspanprime, hnorm⟩ := hinert hneg
      exfalso
      have hnormP : P.absNorm = 2 := absNorm_eq_two_of_mem K P hprime htwo hf
      have hle : Ideal.span {((2 : ℕ) : 𝓞 K)} ≤ P :=
        (Ideal.span_singleton_le_iff_mem P).mpr (by simpa using htwo)
      have hne : Ideal.span {((2 : ℕ) : 𝓞 K)} ≠ ⊥ := by simp
      have : (Ideal.span {((2 : ℕ) : 𝓞 K)}).IsPrime := hspanprime
      have : P.IsPrime := hprime
      have heq : Ideal.span {((2 : ℕ) : 𝓞 K)} = P :=
        (Ring.DimensionLeOne.prime_le_prime_iff_eq hne).mp hle
      rw [heq] at hnorm
      rw [hnormP] at hnorm
      norm_num at hnorm
  · intro hmod
    have h8 : t % 8 = 1 := by
      rw [Int.modEq_iff_dvd] at hmod
      omega
    have h4 : t % 4 = 1 := by omega
    have hD' : discr K = t := by
      rw [hD, ite_eq_left h4]
    have hks1 : kroneckerSym (discr K) 2 = 1 := by
      rw [hD', kroneckerSym_two]
      unfold kroneckerAtTwo
      split_ifs <;> omega
    obtain ⟨P, Q, hPQ, hP, hQ, hspan, hnP, -, -⟩ := hsplit hks1
    have h2mem : ((2 : ℕ) : 𝓞 K) ∈ P * Q := by
      rw [← hspan]
      exact Ideal.mem_span_singleton_self _
    have htwoP : (2 : 𝓞 K) ∈ P := by
      have h := IsConcreteLE.le_iff.mp (Ideal.mul_le_left (I := P) (J := Q)) h2mem
      simpa using h
    have htwoQ : (2 : 𝓞 K) ∈ Q := by
      have h := IsConcreteLE.le_iff.mp (Ideal.mul_le_right (I := P) (J := Q)) h2mem
      simpa using h
    have hP0 : P ≠ ⊥ := by
      intro hbot
      simp [hbot] at htwoP
    have hQ0 : Q ≠ ⊥ := by
      intro hbot
      simp [hbot] at htwoQ
    have hpP : Prime P := Ideal.prime_of_isPrime hP0 hP
    have : P.IsPrime := hP
    have : Q.IsPrime := hQ
    have hprime2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
    have hLy : P.LiesOver (Ideal.span {(2 : ℤ)}) :=
      (Ideal.liesOver_span_iff hP.ne_top hprime2).mpr (by simpa using htwoP)
    have := hLy
    have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(2 : ℤ)}) =
        Ideal.span {(2 : 𝓞 K)} := by
      simp [Ideal.map_span]
    have hspan0 : Ideal.span {(2 : 𝓞 K)} ≠ ⊥ := by simp
    have he' := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
      (Ideal.span {(2 : ℤ)}) P (hmap ▸ hspan0)
    rw [hmap] at he'
    have hfinPQ : FiniteMultiplicity P (P * Q) :=
      hpP.finiteMultiplicity_mul (FiniteMultiplicity.of_prime_left hpP hP0)
        (FiniteMultiplicity.of_prime_left hpP hQ0)
    have hmultP : multiplicity P P = 1 :=
      multiplicity_self (FiniteMultiplicity.of_prime_left hpP hP0)
    have hmultQ : multiplicity P Q = 0 := by
      apply multiplicity_eq_zero_of_not_dvd
      intro hdvd
      rw [Ideal.dvd_iff_le] at hdvd
      have heq : Q = P := (Ring.DimensionLeOne.prime_le_prime_iff_eq hQ0).mp hdvd
      exact hPQ heq.symm
    have he : P.ramificationIdx ℤ = 1 := by
      rw [he']
      rw [Nat.cast_ofNat] at hspan
      rw [hspan, multiplicity_mul hpP hfinPQ, hmultP, hmultQ, add_zero]
    have hf : P.inertiaDeg ℤ = 1 := by
      have : Infinite (𝓞 K) :=
        Infinite.of_injective _ (Int.cast_injective (α := 𝓞 K))
      have hpow := Ideal.pow_inertiaDeg 2 P
      rw [hnP] at hpow
      have h2 : (2 : ℕ) ^ P.inertiaDeg ℤ = 2 ^ 1 := by
        rw [pow_one]
        exact hpow
      exact Nat.pow_right_injective le_rfl h2
    exact ⟨P, (mem_twoUnramifiedDegreeOnePrimes P).mpr ⟨hP, htwoP, he, hf⟩⟩

end

end MetaMathlibExt
