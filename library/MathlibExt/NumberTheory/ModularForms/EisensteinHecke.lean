/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinWeightTwoIndependence
public import MathlibExt.NumberTheory.ModularForms.HeckeMultiplicative
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# The Hecke recurrence for the twisted divisor sums of Eisenstein series

The twisted divisor sums are `EisensteinSeries.sigmaChar`: in weight `k`,
`EisensteinSeries.sigmaChar (k - 1) ψ φ n = ∑_{d ∣ n} ψ(n/d) φ(d) d^{k-1}`, with `k - 1` the
truncated subtraction of natural numbers. For primitive characters and positive weight they are,
for `n ≥ 1`, the `q`-coefficients of the Eisenstein series `E_k^{ψ,φ}` of Stein, §5.3; for
arbitrary data the divisor sum is used as an arithmetic function. That the series is a modular
form and an eigenform of `T_p` is a separate result (Stein, §5.3), not proved here.

* `MetaMathlibExt.EisensteinHecke.eisFun`: the twisted divisor sum as a multiplicative arithmetic
  function, with the multiplicativity `sigmaChar_mul` and the prime-power formula
  `sigmaChar_prime_pow`.
* `MetaMathlibExt.EisensteinHecke.isHeckeRec_sigmaChar`: the twisted divisor sums satisfy the Hecke
  recurrence with eigenvalue `ψ(p) + φ(p) p^{k-1}` at every prime `p`, in the form `IsHeckeRec`;
  it is derived from `EisensteinSeries.isEigensystem_sigmaChar`.
* `MetaMathlibExt.EisensteinHecke.isHeckeRec_raise`: the recurrence passes to `f(q^t)`, `t ∣ N`.
-/

@[expose] public section
open ArithmeticFunction MetaMathlibExt.HeckeMultiplicative

namespace MetaMathlibExt.EisensteinHecke

variable (k : ℕ) {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

/-- The arithmetic function `(n ↦ ψ(n)) * (n ↦ φ(n) n^{k-1})`, the Dirichlet convolution of the
characters `ψ` and `φ` (as arithmetic functions, `0` at `0`), the second multiplied pointwise by
`n ↦ n^{k-1}` with truncated `k - 1`. -/
noncomputable def eisFun : ArithmeticFunction ℂ :=
  (toArithmeticFunction fun x => ψ (x : ZMod u)) *
    ((toArithmeticFunction fun x => φ (x : ZMod v)).pmul (ArithmeticFunction.pow (k - 1) :
      ArithmeticFunction ℂ))

/-- `eisFun k ψ φ` is the twisted divisor sum `EisensteinSeries.sigmaChar (k - 1) ψ φ`: at every
`n`, both are `∑_{d ∣ n} ψ(n/d) φ(d) d^{k-1}`, with truncated `k - 1`. -/
theorem eisFun_apply (n : ℕ) : eisFun k ψ φ n = EisensteinSeries.sigmaChar (k - 1) ψ φ n := by
  rw [eisFun, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun a b =>
    (toArithmeticFunction fun x => ψ (x : ZMod u)) a *
    ((toArithmeticFunction fun x => φ (x : ZMod v)).pmul (ArithmeticFunction.pow (k - 1) :
      ArithmeticFunction ℂ)) b), EisensteinSeries.sigmaChar]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  have hnd : n / d ≠ 0 := by
    have := Nat.mem_divisors.1 hd
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero this.2) this.1)
      (Nat.pos_of_ne_zero hd0)).ne'
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.pow_apply]
  simp [toArithmeticFunction, hd0, hnd, mul_assoc]

theorem isMultiplicative_eisFun : (eisFun k ψ φ).IsMultiplicative :=
  (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ).mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction φ).pmul
      isMultiplicative_pow.natCast)

variable {k ψ φ}

/-- **Multiplicativity of the twisted divisor sums.** For coprime `m` and `n`,
`σ(mn) = σ(m) σ(n)`, where `σ = EisensteinSeries.sigmaChar (k - 1) ψ φ`. -/
theorem sigmaChar_mul {m n : ℕ} (h : m.Coprime n) :
    EisensteinSeries.sigmaChar (k - 1) ψ φ (m * n) =
      EisensteinSeries.sigmaChar (k - 1) ψ φ m * EisensteinSeries.sigmaChar (k - 1) ψ φ n := by
  rw [← eisFun_apply, ← eisFun_apply, ← eisFun_apply]
  exact (isMultiplicative_eisFun k ψ φ).map_mul_of_coprime h

/-- **The twisted divisor sums at prime powers.** For a prime `p` and `r : ℕ`,
`σ(p^r) = heckeSeq (ψ(p) + φ(p) p^{k-1}) (ψ(p) φ(p) p^{k-1}) r`, the complete homogeneous sum of
degree `r` in `ψ(p)` and `φ(p) p^{k-1}`, where `σ = EisensteinSeries.sigmaChar (k - 1) ψ φ` and
`k - 1` is truncated. -/
theorem sigmaChar_prime_pow {p : ℕ} (hp : p.Prime) (r : ℕ) :
    EisensteinSeries.sigmaChar (k - 1) ψ φ (p ^ r) =
      heckeSeq (ψ (p : ZMod u) + φ (p : ZMod v) * (p : ℂ) ^ (k - 1))
        (ψ (p : ZMod u) * (φ (p : ZMod v) * (p : ℂ) ^ (k - 1))) r := by
  rw [heckeSeq_add_mul, EisensteinSeries.sigmaChar, Nat.divisors_prime_pow hp, Finset.sum_map,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div (by omega) hp.pos, show r + 1 - 1 - j = r - j by omega,
    show r - (r - j) = j by omega, Nat.cast_pow, map_pow, Nat.cast_pow, map_pow]
  push_cast
  ring

/-- **Twisted divisor sums satisfy the Hecke recurrence.** For Dirichlet
characters `ψ` mod `u` and `φ` mod `v`, every `N` and every prime `p` (the hypothesis `p ∤ N` of
`IsHeckeRec` is not used), the twisted divisor sums
`σ(n) = EisensteinSeries.sigmaChar (k - 1) ψ φ n = ∑_{d ∣ n} ψ(n/d) φ(d) d^{k-1}` satisfy
$$\sigma(pn) + \psi(p)\varphi(p)p^{k-1}\,\sigma(n/p)
  = \bigl(\psi(p) + \varphi(p)p^{k-1}\bigr)\,\sigma(n),$$
with `σ(n/p) = 0` when `p ∤ n`. Here `k - 1` is the truncated subtraction of natural numbers and
`σ(0) = 0`. This is the form `IsHeckeRec` of `EisensteinSeries.isEigensystem_sigmaChar`, with
`σ(p) = ψ(p) + φ(p) p^{k-1}` (`EisensteinSeries.sigmaChar_prime`).

For primitive characters `ψ`, `φ` and positive weight `k`, `σ(n)`, `n ≥ 1`, is the coefficient of
`q^n` in the Eisenstein series `E_k^{ψ,φ}` of Stein, §5.3; for arbitrary data `σ` is used as an
arithmetic function. The recurrence is the one satisfied by the coefficients of a `T_p`-eigenform
with eigenvalue `ψ(p) + φ(p) p^{k-1}`. That `E_k^{ψ,φ}` is a modular form and such an eigenform is
Stein's separate result (Theorem 5.10, under its hypotheses on `ψ`, `φ` and `k`), not proved here.

Source: W. Stein, *Modular Forms, a Computational Approach*, Graduate Studies in Mathematics 79,
AMS (2007), §5.3, Theorem 5.10 and the remark after it, p. 88 (the eigenvalue of `T_m` is the
coefficient of `q^m`). -/
theorem isHeckeRec_sigmaChar (N : ℕ) :
    IsHeckeRec (fun p => ψ (p : ZMod u) + φ (p : ZMod v) * (p : ℂ) ^ (k - 1))
      (fun p => ψ (p : ZMod u) * (φ (p : ZMod v) * (p : ℂ) ^ (k - 1))) N
      (EisensteinSeries.sigmaChar (k - 1) ψ φ) := by
  intro p hp _ n
  have h := (EisensteinSeries.isEigensystem_sigmaChar (k - 1) ψ φ).2 p hp n
  rw [EisensteinSeries.sigmaChar_prime (k - 1) ψ φ hp] at h
  dsimp only
  linear_combination h

section Rec

variable {R : Type*} [CommRing R] {a b : ℕ → R} {N : ℕ}

-- Solutions of the Hecke recurrence form a module.
theorem isHeckeRec_add {c c' : ℕ → R} (hc : IsHeckeRec a b N c) (hc' : IsHeckeRec a b N c') :
    IsHeckeRec a b N (c + c') := fun p hp hpN n => by
  have h := hc p hp hpN n
  have h' := hc' p hp hpN n
  simp only [Pi.add_apply]
  split_ifs at h h' ⊢ <;> linear_combination h + h'

theorem isHeckeRec_smul (x : R) {c : ℕ → R} (hc : IsHeckeRec a b N c) :
    IsHeckeRec a b N (x • c) := fun p hp hpN n => by
  have h := hc p hp hpN n
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs at h ⊢ <;> linear_combination x * h

-- The recurrence passes to `n ↦ c (n / t)` on the multiples of `t`, for `t ∣ N`: the
-- coefficients of `f(q^t)`.
theorem isHeckeRec_raise {t : ℕ} (ht : t ∣ N) {c : ℕ → R} (hc : IsHeckeRec a b N c) :
    IsHeckeRec a b N (fun n => if t ∣ n then c (n / t) else 0) := by
  intro p hp hpN n
  dsimp only
  have hpt : p.Coprime t := (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hpN (h.trans ht)
  by_cases htn : t ∣ n
  · obtain ⟨m, rfl⟩ := htn
    have ht0 : 0 < t := Nat.pos_of_ne_zero fun h => by
      subst h; exact hpN (by rw [Nat.zero_dvd.1 ht]; exact dvd_zero p)
    have h1 : t ∣ p * (t * m) := ⟨p * m, by ring⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
      ite_eq_left_of_eq_true _ _ (eq_true (dvd_mul_right t m)),
      show p * (t * m) / t = p * m by rw [mul_left_comm, Nat.mul_div_cancel_left _ ht0],
      Nat.mul_div_cancel_left _ ht0]
    have hiff : p ∣ t * m ↔ p ∣ m := ⟨fun h => hpt.dvd_of_dvd_mul_left h, fun h => h.mul_left t⟩
    have h := hc p hp hpN m
    by_cases hpm : p ∣ m
    · obtain ⟨m', rfl⟩ := hpm
      have hp0 := hp.pos
      rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 (dvd_mul_right p m'))),
        ite_eq_left_of_eq_true _ _ (eq_true (dvd_mul_right p m'))] at *
      rw [show t * (p * m') / p = t * m' by rw [mul_left_comm, Nat.mul_div_cancel_left _ hp0],
        ite_eq_left_of_eq_true _ _ (eq_true (dvd_mul_right t m')), Nat.mul_div_cancel_left _ ht0]
      rwa [Nat.mul_div_cancel_left _ hp0] at h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => hpm (hiff.1 h')))]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hpm)] at h
      exact h
  · have h1 : ¬t ∣ p * n := fun h => htn (hpt.symm.dvd_of_dvd_mul_left h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false htn)]
    split_ifs with hpn h2
    · exact absurd (h2.trans (Nat.div_dvd_of_dvd hpn)) htn
    · simp
    · simp

end Rec

end MetaMathlibExt.EisensteinHecke
