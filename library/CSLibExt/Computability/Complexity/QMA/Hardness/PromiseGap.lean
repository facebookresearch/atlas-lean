/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.Completeness
public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.Soundness
public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.PauliForm
public import CSLibExt.Computability.Complexity.QMA.Hardness.AmplifiedSize

/-!
# The promise gap of the Feynman–Kitaev Hamiltonian of an amplified verifier

Let a verifier circuit with $T \ge 1$ gates accept some unit witness with probability at least
$1 - 2^{-P}$ on a yes-instance, and every unit witness with probability at most $2^{-P}$ on a
no-instance. By completeness of the Feynman–Kitaev construction (the history state has energy
$(1 - p)/(T + 1)$) and by its soundness bound $(1 - s)/(8 (T + 1)^3)$, the ground energy of its
Feynman–Kitaev Hamiltonian $H$ is

* at most $A(T, P) = 2^{-P} / (T + 1)$ on a yes-instance (`groundEnergy_fkHamiltonian_le_gapLow`);
* at least $B(T, P) = (1 - 2^{-P}) / (8 (T + 1)^3)$ on a no-instance
  (`gapHigh_le_groundEnergy_fkHamiltonian`).

Both thresholds are rational numbers given by explicit formulas in $T$ and $P$ (`gapLow`,
`gapHigh`). If $64 (T + 1)^2 \le 2^P$, then $B - A \ge 1 / (16 (T + 1)^3)$
(`gapLow_add_le_gapHigh`).
The same bounds hold for the matrix of the computable Pauli expansion of $H$
(`groundEnergy_toMatrix_fkPauliTerms_le_gapLow`, `gapHigh_le_groundEnergy_toMatrix_fkPauliTerms`).
`fk_promise_gap` states all of this for a verifier family.

The exponent $P$ must be chosen before the amplified circuit is built, while $T$ grows with $P$.
For a polynomial $D$ with natural-number coefficients, $p = 64 (D + 1)$ (`gapExponent`) satisfies
$64 (T + 1)^2 \le 2^{p(n)}$ for every $n$ and every $T \le D(n) (p(n) + 1)^2$
(`pow_two_gapExponent_ge`). For parallel repetition of a verifier with gap $1/q$ and at most
$S(n)$ gates, the amplified circuit has at most $D(n) (p(n) + 1)^2$ gates for
$D = 2 q^2 (X + S) + 8 (2 q^2 + 1)^2 + 1$ (`amplifiedCoeff`), so
$p = 64 (D + 1)$ works (`kfold_gapExponent`).

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; J. Kempe, A. Y. Kitaev and O. Regev, The complexity of
the local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097
(arXiv:quant-ph/0406180), Section 2; C. Marriott and J. Watrous, Quantum Arthur-Merlin games,
Computational Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Section 3.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.Hardness

set_option autoImplicit false

open scoped Matrix ComplexOrder
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.FeynmanKitaev Cslib.Complexity.Classes.QMA.FeynmanKitaev.PauliForm
open Cslib.Complexity.Classes.QMA.LocalityReduction (toMatrix)

/-! ## The thresholds -/

/-- **Yes-threshold.** For a gate count $T$ and an error exponent $P$, the rational number
$A(T, P) = 2^{-P} / (T + 1)$. -/
def gapLow (T P : ℕ) : ℚ := ((2 : ℚ) ^ P)⁻¹ / ((T : ℚ) + 1)

/-- **No-threshold.** For a gate count $T$ and an error exponent $P$, the rational number
$B(T, P) = (1 - 2^{-P}) / (8 (T + 1)^3)$. -/
def gapHigh (T P : ℕ) : ℚ := (1 - ((2 : ℚ) ^ P)⁻¹) / (8 * ((T : ℚ) + 1) ^ 3)

theorem gapLow_cast (T P : ℕ) :
    ((gapLow T P : ℚ) : ℝ) = ((2 : ℝ) ^ P)⁻¹ / ((T : ℝ) + 1) := by
  simp [gapLow]

theorem gapHigh_cast (T P : ℕ) :
    ((gapHigh T P : ℚ) : ℝ) = (1 - ((2 : ℝ) ^ P)⁻¹) / (8 * ((T : ℝ) + 1) ^ 3) := by
  simp [gapHigh]

/-- **The promise gap.** If $64 (T + 1)^2 \le 2^P$, then
$B(T, P) - A(T, P) \ge 1 / (16 (T + 1)^3)$. -/
theorem gapLow_add_le_gapHigh {T P : ℕ} (hP : 64 * (T + 1) ^ 2 ≤ 2 ^ P) :
    1 / (16 * ((T : ℚ) + 1) ^ 3) ≤ gapHigh T P - gapLow T P := by
  have hPq : 64 * ((T : ℚ) + 1) ^ 2 ≤ 2 ^ P := by exact_mod_cast hP
  unfold gapHigh gapLow
  set u : ℚ := (T : ℚ) + 1 with hu
  have hu1 : 1 ≤ u := by simp [hu]
  have h2 : (0 : ℚ) < 2 ^ P := by positivity
  set e : ℚ := ((2 : ℚ) ^ P)⁻¹ with he
  have he0 : 0 ≤ e := by positivity
  have hes : e * (64 * u ^ 2) ≤ 1 := by
    rw [he, inv_mul_le_iff₀ h2]
    linarith
  have hu0 : 0 < u := by linarith
  have key : (1 - e) / (8 * u ^ 3) - e / u = (1 - e - 8 * e * u ^ 2) / (8 * u ^ 3) := by
    field_simp
  rw [key, div_le_div_iff₀ (by positivity) (by positivity)]
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
  have he1 : e ≤ 1 / 64 := by nlinarith
  have hu3 : 0 < u ^ 3 := by positivity
  nlinarith

/-- **The gap is positive.** If $64 (T + 1)^2 \le 2^P$, then $A(T, P) < B(T, P)$. -/
theorem gapLow_lt_gapHigh {T P : ℕ} (hP : 64 * (T + 1) ^ 2 ≤ 2 ^ P) :
    gapLow T P < gapHigh T P := by
  have h := gapLow_add_le_gapHigh hP
  have : (0 : ℚ) < 1 / (16 * ((T : ℚ) + 1) ^ 3) := by positivity
  linarith

/-! ## Choosing the error exponent -/

/-- **Error exponent.** For a polynomial $D$ with natural-number coefficients, the polynomial
$p = 64 (D + 1)$. -/
noncomputable def gapExponent (D : Polynomial ℕ) : Polynomial ℕ := 64 * (D + 1)

theorem eval_gapExponent (D : Polynomial ℕ) (n : ℕ) :
    (gapExponent D).eval n = 64 * (D.eval n + 1) := by
  simp [gapExponent]

-- The arithmetic core of `pow_two_gapExponent_ge`.
private theorem pow_two_ge_of_le (D T : ℕ) (hT : T ≤ D * (64 * (D + 1) + 1) ^ 2) :
    64 * (T + 1) ^ 2 ≤ 2 ^ (64 * (D + 1)) := by
  set u := D + 1 with hu
  have hu1 : 1 ≤ u := by omega
  have h1 : T + 1 ≤ 65 ^ 2 * u ^ 3 := by
    have h0 : 64 * u + 1 ≤ 65 * u := by omega
    have h3 : (64 * u + 1) ^ 2 ≤ (65 * u) ^ 2 := Nat.pow_le_pow_left h0 2
    have h4 : D * (64 * u + 1) ^ 2 + 1 ≤ u * (64 * u + 1) ^ 2 := by
      have : 1 ≤ (64 * u + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have e : u * (64 * u + 1) ^ 2 = D * (64 * u + 1) ^ 2 + (64 * u + 1) ^ 2 := by
        rw [hu]
        ring
      omega
    calc T + 1 ≤ u * (64 * u + 1) ^ 2 := by omega
      _ ≤ u * (65 * u) ^ 2 := Nat.mul_le_mul_left _ h3
      _ = 65 ^ 2 * u ^ 3 := by ring
  have h2 : u ^ 6 ≤ (2 ^ u) ^ 6 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 6
  have h5 : 2 ^ 58 ≤ 2 ^ (58 * u) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 64 * (T + 1) ^ 2 ≤ 64 * (65 ^ 2 * u ^ 3) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
    _ = (64 * 65 ^ 4) * u ^ 6 := by ring
    _ ≤ 2 ^ 58 * (2 ^ u) ^ 6 := Nat.mul_le_mul (by norm_num) h2
    _ ≤ 2 ^ (58 * u) * (2 ^ u) ^ 6 := Nat.mul_le_mul_right _ h5
    _ = 2 ^ (64 * u) := by rw [← pow_mul, ← pow_add]; ring_nf

/-- **The error exponent beats the gate count.** For a polynomial $D$ with natural-number
coefficients, $p = 64 (D + 1)$, every $n$ and every $T \le D(n) (p(n) + 1)^2$, we have
$64 (T + 1)^2 \le 2^{p(n)}$, that is, $2^{-p(n)} (T + 1)^2 \le 1/64$. -/
theorem pow_two_gapExponent_ge {D : Polynomial ℕ} {n T : ℕ}
    (hT : T ≤ D.eval n * ((gapExponent D).eval n + 1) ^ 2) :
    64 * (T + 1) ^ 2 ≤ 2 ^ (gapExponent D).eval n := by
  rw [eval_gapExponent] at hT ⊢
  exact pow_two_ge_of_le _ _ hT

/-- **Size coefficient of the amplified verifier.** For polynomials $q$ (the inverse gap) and $S$
(the gate count) with natural-number coefficients, the polynomial
$2 q^2 (X + S) + 8 (2 q^2 + 1)^2 + 1$. -/
noncomputable def amplifiedCoeff (q size : Polynomial ℕ) : Polynomial ℕ :=
  2 * q ^ 2 * (Polynomial.X + size) + 8 * (2 * q ^ 2 + 1) ^ 2 + 1

theorem eval_amplifiedCoeff (q size : Polynomial ℕ) (n : ℕ) :
    (amplifiedCoeff q size).eval n =
      2 * q.eval n ^ 2 * (n + size.eval n) + 8 * (2 * q.eval n ^ 2 + 1) ^ 2 + 1 := by
  simp [amplifiedCoeff]

/-- **The error exponent for parallel repetition.** Let $p = 64 (D + 1)$ with
$D = 2 q^2 (X + S) + 8 (2 q^2 + 1)^2 + 1$. If a gate list has at most $S(n)$ gates and the number
of copies is $k \le 2 q(n)^2 (p(n) + 1)$, then the $k$-fold threshold verifier on inputs of length
$n$, with $T$ gates, satisfies $64 (T + 1)^2 \le 2^{p(n)}$. -/
theorem kfold_gapExponent {k t n m a : ℕ} {gs : List QGate} {q size : Polynomial ℕ}
    (hk : k ≤ 2 * q.eval n ^ 2 * ((gapExponent (amplifiedCoeff q size)).eval n + 1))
    (hS : gs.length ≤ size.eval n) :
    64 * ((kfoldGates k t n m a gs).length + 1) ^ 2 ≤
      2 ^ (gapExponent (amplifiedCoeff q size)).eval n := by
  have h := length_kfoldGates_le_mul (T := t) (m := m) (a := a) (n := n) (Q := q.eval n ^ 2) hk hS
  rw [← eval_amplifiedCoeff] at h
  exact pow_two_gapExponent_ge h

/-! ## Ground-energy bounds for one instance -/

section Instance

variable {x : List Bool} {m a : ℕ} {gs : List QGate}

/-- **Yes-instances: low ground energy.** For gates well formed on $|x| + m + a$ qubits, $T \ge 1$
gates and a unit witness accepted with probability at least $1 - 2^{-P}$, the ground energy of the
Feynman–Kitaev Hamiltonian is at most $A(T, P) = 2^{-P} / (T + 1)$. -/
theorem groundEnergy_fkHamiltonian_le_gapLow
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length) {P : ℕ}
    {ψ : Fin (2 ^ m) → ℂ} (hψ : sqNorm ψ = 1)
    (hacc : 1 - ((2 : ℝ) ^ P)⁻¹ ≤
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)))
    (hH : (fkHamiltonian x m a gs).IsHermitian) :
    groundEnergy (fkHamiltonian x m a gs) hH ≤ (gapLow gs.length P : ℝ) := by
  have h := groundEnergy_le_re_star_dotProduct hH (sqNorm_historyState hgs hψ)
  rw [historyState_fkHamiltonian_energy hgs hT hψ, Complex.ofReal_re] at h
  refine h.trans ?_
  rw [gapLow_cast]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **No-instances: high ground energy.** For gates well formed on $|x| + m + a$ qubits,
$T \ge 1$ gates and acceptance probability at most $2^{-P}$ for every unit witness, the ground
energy of the Feynman–Kitaev Hamiltonian is at least $B(T, P) = (1 - 2^{-P}) / (8 (T + 1)^3)$. -/
theorem gapHigh_le_groundEnergy_fkHamiltonian
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length) {P : ℕ}
    (hsound : ∀ ψ : Fin (2 ^ m) → ℂ, sqNorm ψ = 1 →
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) ≤ ((2 : ℝ) ^ P)⁻¹)
    (hH : (fkHamiltonian x m a gs).IsHermitian) :
    (gapHigh gs.length P : ℝ) ≤ groundEnergy (fkHamiltonian x m a gs) hH := by
  rw [gapHigh_cast, groundEnergy_congr rfl hH (fkHamiltonian_posSemidef hgs hT).isHermitian]
  exact groundEnergy_fkHamiltonian_ge_of_le hgs hT hsound

/-- **The Pauli expansion is Hermitian.** -/
theorem toMatrix_fkPauliTerms_isHermitian
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length) :
    (toMatrix (x.length + m + a + gs.length) (fkPauliTerms x m a gs)).IsHermitian := by
  rw [toMatrix_fkPauliTerms_of_wellFormed hgs hT]
  exact (fkHamiltonian_posSemidef hgs hT).isHermitian

/-- **Yes-instances: low ground energy of the Pauli expansion.** Let every one of the $T \ge 1$
gates be well-formed on the $|x| + m + a$ system qubits, and let some unit witness be accepted
with probability at least $1 - 2^{-P}$. Then the matrix of the computable Pauli expansion of the
Feynman–Kitaev Hamiltonian has ground energy at most $A(T, P)$. -/
theorem groundEnergy_toMatrix_fkPauliTerms_le_gapLow
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length) {P : ℕ}
    {ψ : Fin (2 ^ m) → ℂ} (hψ : sqNorm ψ = 1)
    (hacc : 1 - ((2 : ℝ) ^ P)⁻¹ ≤
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)))
    (hH : (toMatrix (x.length + m + a + gs.length) (fkPauliTerms x m a gs)).IsHermitian) :
    groundEnergy (toMatrix (x.length + m + a + gs.length) (fkPauliTerms x m a gs)) hH ≤
      (gapLow gs.length P : ℝ) := by
  rw [groundEnergy_congr (toMatrix_fkPauliTerms_of_wellFormed hgs hT) hH
    (fkHamiltonian_posSemidef hgs hT).isHermitian]
  exact groundEnergy_fkHamiltonian_le_gapLow hgs hT hψ hacc _

/-- **No-instances: high ground energy of the Pauli expansion.** Let every one of the $T \ge 1$
gates be well-formed on the $|x| + m + a$ system qubits, and let every unit witness be accepted
with probability at most $2^{-P}$. Then the matrix of the computable Pauli expansion of the
Feynman–Kitaev Hamiltonian has ground energy at least $B(T, P)$. -/
theorem gapHigh_le_groundEnergy_toMatrix_fkPauliTerms
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length) {P : ℕ}
    (hsound : ∀ ψ : Fin (2 ^ m) → ℂ, sqNorm ψ = 1 →
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) ≤ ((2 : ℝ) ^ P)⁻¹)
    (hH : (toMatrix (x.length + m + a + gs.length) (fkPauliTerms x m a gs)).IsHermitian) :
    (gapHigh gs.length P : ℝ) ≤
      groundEnergy (toMatrix (x.length + m + a + gs.length) (fkPauliTerms x m a gs)) hH := by
  rw [groundEnergy_congr (toMatrix_fkPauliTerms_of_wellFormed hgs hT) hH
    (fkHamiltonian_posSemidef hgs hT).isHermitian]
  exact gapHigh_le_groundEnergy_fkHamiltonian hgs hT hsound _

end Instance

/-! ## The promise gap for a verifier family -/

/-- **Promise gap of the Feynman–Kitaev Hamiltonian of an amplified verifier.** Let a verifier
family assign to each input $x$ a witness length $w(|x|)$, an ancilla count $a(|x|)$, an error
exponent $P(|x|)$ and a list of $T(x) \ge 1$ gates well formed on $|x| + w(|x|) + a(|x|)$ qubits,
with $64 (T(x) + 1)^2 \le 2^{P(|x|)}$. Suppose that on every yes-instance some unit witness is
accepted with probability at least $1 - 2^{-P(|x|)}$, and that on every no-instance every unit
witness is accepted with probability at most $2^{-P(|x|)}$. Write $H_x$ for the matrix of the
computable Pauli expansion of the Feynman–Kitaev Hamiltonian of $x$, $A(x) = A(T(x), P(|x|))$ and
$B(x) = B(T(x), P(|x|))$. Then $H_x$ is the Feynman–Kitaev Hamiltonian and is positive
semidefinite, its ground energy is at most $A(x)$ on yes-instances and at least $B(x)$ on
no-instances, and $B(x) - A(x) \ge 1 / (16 (T(x) + 1)^3)$ for every $x$. -/
theorem fk_promise_gap (Yes No : Set (List Bool)) (wit anc P : ℕ → ℕ)
    (gates : List Bool → List QGate)
    (hwf : ∀ x, ∀ g ∈ gates x, QGateWellFormed (x.length + wit x.length + anc x.length) g)
    (hT : ∀ x, 1 ≤ (gates x).length)
    (hP : ∀ x, 64 * ((gates x).length + 1) ^ 2 ≤ 2 ^ P x.length)
    (hcomplete : ∀ x ∈ Yes, ∃ ψ : Fin (2 ^ wit x.length) → ℂ, sqNorm ψ = 1 ∧
      1 - ((2 : ℝ) ^ P x.length)⁻¹ ≤
        acceptProb (applyCircuit (x.length + wit x.length + anc x.length) (gates x)
          (initState x (wit x.length) (anc x.length) ψ)))
    (hsound : ∀ x ∈ No, ∀ ψ : Fin (2 ^ wit x.length) → ℂ, sqNorm ψ = 1 →
      acceptProb (applyCircuit (x.length + wit x.length + anc x.length) (gates x)
        (initState x (wit x.length) (anc x.length) ψ)) ≤ ((2 : ℝ) ^ P x.length)⁻¹) :
    (∀ x, toMatrix (x.length + wit x.length + anc x.length + (gates x).length)
        (fkPauliTerms x (wit x.length) (anc x.length) (gates x)) =
      fkHamiltonian x (wit x.length) (anc x.length) (gates x)) ∧
    (∀ x, (fkHamiltonian x (wit x.length) (anc x.length) (gates x)).PosSemidef) ∧
    (∀ x ∈ Yes, ∀ hH : (toMatrix (x.length + wit x.length + anc x.length + (gates x).length)
        (fkPauliTerms x (wit x.length) (anc x.length) (gates x))).IsHermitian,
      groundEnergy (toMatrix (x.length + wit x.length + anc x.length + (gates x).length)
        (fkPauliTerms x (wit x.length) (anc x.length) (gates x))) hH ≤
        (gapLow (gates x).length (P x.length) : ℝ)) ∧
    (∀ x ∈ No, ∀ hH : (toMatrix (x.length + wit x.length + anc x.length + (gates x).length)
        (fkPauliTerms x (wit x.length) (anc x.length) (gates x))).IsHermitian,
      (gapHigh (gates x).length (P x.length) : ℝ) ≤
        groundEnergy (toMatrix (x.length + wit x.length + anc x.length + (gates x).length)
          (fkPauliTerms x (wit x.length) (anc x.length) (gates x))) hH) ∧
    (∀ x, 1 / (16 * (((gates x).length : ℚ) + 1) ^ 3) ≤
      gapHigh (gates x).length (P x.length) - gapLow (gates x).length (P x.length)) := by
  refine ⟨fun x => toMatrix_fkPauliTerms_of_wellFormed (hwf x) (hT x),
    fun x => fkHamiltonian_posSemidef (hwf x) (hT x), fun x hx hH => ?_,
    fun x hx hH => gapHigh_le_groundEnergy_toMatrix_fkPauliTerms (hwf x) (hT x)
      (hsound x hx) hH,
    fun x => gapLow_add_le_gapHigh (hP x)⟩
  obtain ⟨ψ, hψ, hacc⟩ := hcomplete x hx
  exact groundEnergy_toMatrix_fkPauliTerms_le_gapLow (hwf x) (hT x) hψ hacc hH

end Cslib.Complexity.Classes.QMA.Hardness
