/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.QMAErrorReduction
public import CSLibExt.Computability.Complexity.QMA.Hardness.Padding
public import CSLibExt.Computability.Complexity.QMA.Hardness.PromiseGap
public import CSLibExt.Computability.Complexity.QMA.Hardness.ZeroPadding

/-!
# The QMA-hardness map to the 2-local Hamiltonian problem, for a locality reducer

Fix a QMA verifier family for a promise problem $(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$: witness
and ancilla polynomials $m$ and $a$, a size polynomial $S$ and a gate generator, with completeness
$2/3$ and soundness $1/3$ (`VerifierData.Decides`; such data exist exactly when the problem is in
QMA, `qmaPromise_iff_exists_decides`). The map of this file sends an input $x$ to an instance of
the 2-local Hamiltonian problem in five steps.

1. Two zero ancillas are added, so that the register is never empty; this changes no acceptance
   probability (`acceptProb_add_two_ancillas`).
2. Parallel repetition with $q = 3$ and the error exponent $p = 64 (D + 1)$ for
   $D = 2 q^2 (X + S) + 8 (2 q^2 + 1)^2 + 1$ gives a verifier with $T(x) \ge 1$ gates, error
   $2^{-p(|x|)}$ and $64 (T(x) + 1)^2 \le 2^{p(|x|)}$ (`amplified_spec`).
3. The Pauli expansion $H_x$ of its Feynman–Kitaev Hamiltonian is a valid $5$-local Pauli
   Hamiltonian with ground energy at most $A(x)$ on yes-instances and at least $B(x)$ on
   no-instances, where $A(x) < B(x)$ are explicit rationals (`fk_spec`).
4. A locality reducer (`IsLocalityReducer`) at accuracy $\varepsilon = (B - A)/4$ maps $H_x$ to
   valid 2-local terms on $n' \ge 2$ qubits, a scale $\sigma > 0$ and a shift $\tau$ with
   $|\lambda(H') - (\lambda(H_x) + \tau)/\sigma| \le \varepsilon / \sigma$.
5. The thresholds are $a' = (A + \tau + \varepsilon)/\sigma$ and
   $b' = (B + \tau - \varepsilon)/\sigma$, so $b' - a' = (B - A)/(2 \sigma) > 0$, and
   $\lceil 1/(b' - a') \rceil$ zero terms are appended to meet the promise gap $1/(m + 1)$.

The output is the bitstring encoding of $(n', \text{terms}, a', b')$, all thresholds being exact
rationals. `hardRedWith_mem_localHamYes` and `hardRedWith_mem_localHamNo` show that yes-instances
map to yes-instances and no-instances to no-instances. Polynomial running time is a separate
statement and is not assumed here.

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; J. Kempe, A. Y. Kitaev and O. Regev, The complexity of
the local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097
(arXiv:quant-ph/0406180), Sections 2, 5 and 6; C. Marriott and J. Watrous, Quantum Arthur-Merlin
games, Computational Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Section 3.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.Hardness

set_option autoImplicit false

open scoped Matrix ComplexOrder
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.FeynmanKitaev Cslib.Complexity.Classes.QMA.FeynmanKitaev.PauliForm
open Cslib.Complexity.Classes.QMA.LocalityReduction (PauliHam Valid WeightLE toMatrix)
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.QMAErrorReduction
open Cslib.Complexity.Classes.QuantumGates (ratEncOfRat toRat_ratEncOfRat)
open Cslib.Complexity.PolynomialEncoding (PolyRaw)

/-! ## Verifier data -/

/-- **Verifier data.** Witness and ancilla polynomials, a size polynomial and a gate generator,
the data of a QMA verifier family. -/
structure VerifierData where
  /-- **Witness length.** The witness length polynomial. -/
  wit : Polynomial ℕ
  /-- **Ancilla count.** The ancilla count polynomial. -/
  anc : Polynomial ℕ
  /-- **Size bound.** The bound on the number of gates. -/
  size : Polynomial ℕ
  /-- **Gate generator.** The gate generator. -/
  gates : List Bool → List QGate

namespace VerifierData

variable (V : VerifierData)

/-- **A verifier family deciding a promise problem.** The gate generator is polynomial-time, the
gate lists have at most $S(|x|)$ gates, each well formed on $|x| + m(|x|) + a(|x|)$ qubits, some
unit witness is accepted with probability at least $2/3$ on every yes-instance, and every unit
witness is accepted with probability at most $1/3$ on every no-instance. -/
def Decides (Yes No : Set (List Bool)) : Prop :=
  IsPolyTime V.gates ∧
    (∀ x, (V.gates x).length ≤ V.size.eval x.length) ∧
    (∀ x, ∀ g ∈ V.gates x,
      QGateWellFormed (x.length + V.wit.eval x.length + V.anc.eval x.length) g) ∧
    (∀ x ∈ Yes,
      ∃ ψ : Fin (2 ^ (V.wit.eval x.length)) → ℂ, sqNorm ψ = 1 ∧
        2 / 3 ≤ acceptProb
          (applyCircuit (x.length + V.wit.eval x.length + V.anc.eval x.length)
            (V.gates x) (initState x (V.wit.eval x.length) (V.anc.eval x.length) ψ))) ∧
    (∀ x ∈ No,
      ∀ ψ : Fin (2 ^ (V.wit.eval x.length)) → ℂ, sqNorm ψ = 1 →
        acceptProb
          (applyCircuit (x.length + V.wit.eval x.length + V.anc.eval x.length)
            (V.gates x) (initState x (V.wit.eval x.length) (V.anc.eval x.length) ψ)) ≤ 1 / 3)

/-- **Ancilla polynomial with two extra qubits.** -/
noncomputable def padAnc : Polynomial ℕ := V.anc + Polynomial.C 2

/-- **Error exponent of the amplified verifier.** $p = 64 (D + 1)$ with
$D = 2 \cdot 3^2 (X + S) + 8 (2 \cdot 3^2 + 1)^2 + 1$. -/
noncomputable def exponent : Polynomial ℕ := gapExponent (amplifiedCoeff (Polynomial.C 3) V.size)

/-- **Number of copies of the amplified verifier.** -/
noncomputable def copies (n : ℕ) : ℕ := parallelRepetitionCount V.exponent (Polynomial.C 3) n

/-- **Acceptance count threshold of the amplified verifier.** -/
noncomputable def threshold (n : ℕ) : ℕ :=
  parallelRepetitionThreshold (fun _ => (2 / 3 : ℝ)) (fun _ => (1 / 3 : ℝ)) (V.copies n) n

/-- **Witness length of the amplified verifier.** -/
noncomputable def ampWit (n : ℕ) : ℕ := V.copies n * V.wit.eval n

/-- **Ancilla count of the amplified verifier.** -/
noncomputable def ampAnc (n : ℕ) : ℕ := kfoldAncilla (V.copies n) n (V.padAnc.eval n)

/-- **Gates of the amplified verifier.** -/
noncomputable def ampGates (x : List Bool) : List QGate :=
  kfoldGates (V.copies x.length) (V.threshold x.length) x.length (V.wit.eval x.length)
    (V.padAnc.eval x.length) (V.gates x)

/-- **Number of qubits of the Feynman–Kitaev Hamiltonian** of the amplified verifier. -/
noncomputable def fkQubits (x : List Bool) : ℕ :=
  x.length + V.ampWit x.length + V.ampAnc x.length + (V.ampGates x).length

/-- **Pauli expansion of the Feynman–Kitaev Hamiltonian** of the amplified verifier. -/
noncomputable def fkHam (x : List Bool) : PauliHam :=
  fkPauliTerms x (V.ampWit x.length) (V.ampAnc x.length) (V.ampGates x)

/-- **Yes-threshold of the Feynman–Kitaev Hamiltonian.** $A(T(x), p(|x|))$. -/
noncomputable def lowThreshold (x : List Bool) : ℚ :=
  gapLow (V.ampGates x).length (V.exponent.eval x.length)

/-- **No-threshold of the Feynman–Kitaev Hamiltonian.** $B(T(x), p(|x|))$. -/
noncomputable def highThreshold (x : List Bool) : ℚ :=
  gapHigh (V.ampGates x).length (V.exponent.eval x.length)

/-- **Accuracy of the locality reduction.** $\varepsilon = (B - A)/4$. -/
noncomputable def accuracy (x : List Bool) : ℚ := (V.highThreshold x - V.lowThreshold x) / 4

end VerifierData

/-- **QMA as verifier data.** A promise problem is in QMA exactly when some verifier data decide
it. -/
theorem qmaPromise_iff_exists_decides {Yes No : Set (List Bool)} :
    QMAPromise Yes No ↔ ∃ V : VerifierData, V.Decides Yes No :=
  ⟨fun ⟨m, a, s, g, h⟩ => ⟨⟨m, a, s, g⟩, h⟩, fun ⟨⟨m, a, s, g⟩, h⟩ => ⟨m, a, s, g, h⟩⟩

/-! ## Two extra ancillas -/

/-- **Two zero ancillas do not change the acceptance probability.** For gates well formed on
$N = |x| + m + a$ qubits and every witness $\psi$, running them on $N + 2$ qubits with $a + 2$
ancillas accepts with the probability of the original circuit. -/
theorem acceptProb_add_two_ancillas {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (ψ : Fin (2 ^ m) → ℂ) :
    acceptProb (applyCircuit (x.length + m + a + 2) gs (initState x m (a + 2) ψ)) =
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) := by
  rw [initState_add_two, applyCircuit_tensorProd_zeroState hgs, acceptProb_tensorProd_zeroState]

namespace VerifierData

variable {V : VerifierData} {Yes No : Set (List Bool)}

theorem eval_padAnc (V : VerifierData) (n : ℕ) : V.padAnc.eval n = V.anc.eval n + 2 := by
  simp [padAnc]

/-! ## The amplified verifier -/

/-- **The amplified verifier.** For verifier data deciding a promise problem, the amplified gate
lists are well formed on $|x| + m'(|x|) + a'(|x|)$ qubits, satisfy
$64 (T(x) + 1)^2 \le 2^{p(|x|)}$, accept some unit witness with probability at least
$1 - 2^{-p(|x|)}$ on yes-instances, and accept every unit witness with probability at most
$2^{-p(|x|)}$ on no-instances. The amplified gate generator is polynomial-time, and the witness
length, the ancilla count and the number of gates are bounded by polynomials in $|x|$. -/
theorem amplified_spec (hV : V.Decides Yes No) :
    (∀ x, ∀ g ∈ V.ampGates x,
      QGateWellFormed (x.length + V.ampWit x.length + V.ampAnc x.length) g) ∧
    (∀ x, 64 * ((V.ampGates x).length + 1) ^ 2 ≤ 2 ^ V.exponent.eval x.length) ∧
    (∀ x ∈ Yes, ∃ Ψ : Fin (2 ^ V.ampWit x.length) → ℂ, sqNorm Ψ = 1 ∧
      1 - ((2 : ℝ) ^ V.exponent.eval x.length)⁻¹ ≤
        acceptProb (applyCircuit (x.length + V.ampWit x.length + V.ampAnc x.length)
          (V.ampGates x) (initState x (V.ampWit x.length) (V.ampAnc x.length) Ψ))) ∧
    (∀ x ∈ No, ∀ Ψ : Fin (2 ^ V.ampWit x.length) → ℂ, sqNorm Ψ = 1 →
      acceptProb (applyCircuit (x.length + V.ampWit x.length + V.ampAnc x.length)
          (V.ampGates x) (initState x (V.ampWit x.length) (V.ampAnc x.length) Ψ)) ≤
        ((2 : ℝ) ^ V.exponent.eval x.length)⁻¹) ∧
    IsPolyTime V.ampGates ∧
    (∃ M A G : Polynomial ℕ, (∀ n, V.ampWit n ≤ M.eval n) ∧ (∀ n, V.ampAnc n ≤ A.eval n) ∧
      ∀ x, (V.ampGates x).length ≤ G.eval x.length) := by
  obtain ⟨hpoly, hsize, hwf, hyes, hno⟩ := hV
  have he := V.eval_padAnc
  have hwf' : ∀ x, ∀ g ∈ V.gates x,
      QGateWellFormed (x.length + V.wit.eval x.length + V.padAnc.eval x.length) g := by
    intro x g hg
    rw [he]
    obtain ⟨h1, h2, h3⟩ := hwf x g hg
    exact ⟨h1, by omega, h3⟩
  have hER := qma_error_reduction_by_parallel_repetition Yes No (fun _ => (2 / 3 : ℝ))
    (fun _ => (1 / 3 : ℝ)) V.exponent (Polynomial.C 3) V.wit V.padAnc V.size V.gates
    ⟨fun _ => ratEncOfRat (2 / 3), PolyRaw.isPolyTime (PolyRaw.const _),
      fun _ => ⟨show (2 / 3 : ℚ).den ≠ 0 from Rat.den_nz _, by
        rw [toRat_ratEncOfRat]; norm_num⟩⟩
    ⟨fun _ => ratEncOfRat (1 / 3), PolyRaw.isPolyTime (PolyRaw.const _),
      fun _ => ⟨show (1 / 3 : ℚ).den ≠ 0 from Rat.den_nz _, by
        rw [toRat_ratEncOfRat]; norm_num⟩⟩
    (fun _ => by simp only [Set.mem_Icc]; norm_num) (fun _ => by simp only [Set.mem_Icc]; norm_num)
    (fun n => by simp) (fun n => by simp only [Polynomial.eval_C]; norm_num)
    hpoly hsize hwf' (fun x => by rw [he]; omega)
    (fun x hx => by
      obtain ⟨ψ, hψ, h⟩ := hyes x hx
      refine ⟨ψ, hψ, ?_⟩
      rw [he]
      exact h.trans_eq (acceptProb_add_two_ancillas (hwf x) ψ).symm)
    (fun x hx ψ hψ => by
      rw [he]
      exact (acceptProb_add_two_ancillas (hwf x) ψ).trans_le (hno x hx ψ hψ))
  obtain ⟨hpt, hsz, hk, -, -, -, hwfR, -, hcompR, hsoundR, -⟩ := hER
  refine ⟨hwfR, fun x => ?_, fun x hx => ?_, hsoundR, hpt, hsz⟩
  · exact kfold_gapExponent (q := Polynomial.C 3) (size := V.size) (hk x.length).2 (hsize x)
  · obtain ⟨ψ, hψ, h⟩ := hyes x hx
    have h' : (2 / 3 : ℝ) ≤ acceptProb
        (applyCircuit (x.length + V.wit.eval x.length + V.padAnc.eval x.length)
          (V.gates x) (initState x (V.wit.eval x.length) (V.padAnc.eval x.length) ψ)) := by
      rw [he]
      exact h.trans_eq (acceptProb_add_two_ancillas (hwf x) ψ).symm
    obtain ⟨hn, hacc⟩ := hcompR x hx ψ hψ h'
    exact ⟨_, hn, hacc⟩

/-! ## The Feynman–Kitaev Hamiltonian of the amplified verifier -/

/-- **The Feynman–Kitaev Hamiltonian of the amplified verifier.** For verifier data deciding a
promise problem and every input $x$, the Pauli expansion $H_x$ is valid on its qubits, is
$5$-local and has a Hermitian matrix; $A(x) < B(x)$; the ground energy of $H_x$ is at most $A(x)$
on yes-instances and at least $B(x)$ on no-instances. -/
theorem fk_spec (hV : V.Decides Yes No) :
    (∀ x, Valid (V.fkQubits x) (V.fkHam x)) ∧
    (∀ x, WeightLE 5 (V.fkHam x)) ∧
    (∀ x, (toMatrix (V.fkQubits x) (V.fkHam x)).IsHermitian) ∧
    (∀ x, V.lowThreshold x < V.highThreshold x) ∧
    (∀ x ∈ Yes, ∀ hH : (toMatrix (V.fkQubits x) (V.fkHam x)).IsHermitian,
      groundEnergy (toMatrix (V.fkQubits x) (V.fkHam x)) hH ≤ (V.lowThreshold x : ℝ)) ∧
    (∀ x ∈ No, ∀ hH : (toMatrix (V.fkQubits x) (V.fkHam x)).IsHermitian,
      (V.highThreshold x : ℝ) ≤ groundEnergy (toMatrix (V.fkQubits x) (V.fkHam x)) hH) := by
  obtain ⟨hwf, hP, hyes, hno, -, -⟩ := amplified_spec hV
  have hT : ∀ x, 1 ≤ (V.ampGates x).length := fun x => one_le_length_kfoldGates _ _ _ _ _ _
  refine ⟨fun x => valid_fkPauliTerms (x := x) (m := V.ampWit x.length) (a := V.ampAnc x.length)
      (gs := V.ampGates x) (fun g hg => ⟨(hwf x g hg).1, (hwf x g hg).2.1⟩) (hT x),
    fun x => weightLE_fkPauliTerms x (V.ampWit x.length) (V.ampAnc x.length) (V.ampGates x),
    fun x => toMatrix_fkPauliTerms_isHermitian (x := x) (m := V.ampWit x.length)
      (a := V.ampAnc x.length) (gs := V.ampGates x) (hwf x) (hT x),
    fun x => gapLow_lt_gapHigh (hP x), fun x hx hH => ?_, fun x hx hH => ?_⟩
  · obtain ⟨Ψ, hΨ, hacc⟩ := hyes x hx
    exact groundEnergy_toMatrix_fkPauliTerms_le_gapLow (x := x) (m := V.ampWit x.length)
      (a := V.ampAnc x.length) (gs := V.ampGates x) (hwf x) (hT x) hΨ hacc hH
  · exact gapHigh_le_groundEnergy_toMatrix_fkPauliTerms (x := x) (m := V.ampWit x.length)
      (a := V.ampAnc x.length) (gs := V.ampGates x) (hwf x) (hT x) (hno x hx) hH

theorem accuracy_pos (hV : V.Decides Yes No) (x : List Bool) : 0 < V.accuracy x := by
  have h := (fk_spec hV).2.2.2.1 x
  unfold accuracy
  linarith

end VerifierData

/-! ## Locality reducers -/

/-- **Locality reducer.** A map $R$ sending a number $n$ of qubits, a rational accuracy
$\varepsilon$ and a Pauli Hamiltonian $H$ to a tuple $(n', \text{terms}, \sigma, \tau)$ is a
locality reducer when, for every valid $H$ on $n$ qubits whose strings have weight at most $5$
and every $\varepsilon > 0$: $n' \ge 2$, every term is a valid 2-local term on $n'$ qubits,
$\sigma > 0$, the Hamiltonian $H'$ of the terms is Hermitian, and
$|\lambda(H') - (\lambda(H) + \tau)/\sigma| \le \varepsilon/\sigma$, where $\lambda$ is the ground
energy. -/
def IsLocalityReducer (R : ℕ → ℚ → PauliHam → ℕ × List LocalTerm × ℚ × ℚ) : Prop :=
  ∀ (n : ℕ) (ε : ℚ) (H : PauliHam), Valid n H → WeightLE 5 H → 0 < ε →
    2 ≤ (R n ε H).1 ∧ (∀ term ∈ (R n ε H).2.1, localTermValid (R n ε H).1 term) ∧
      0 < (R n ε H).2.2.1 ∧
      ∃ hH : (hamiltonian (R n ε H).1 (R n ε H).2.1).IsHermitian,
        ∀ hH₀ : (toMatrix n H).IsHermitian,
          |groundEnergy (hamiltonian (R n ε H).1 (R n ε H).2.1) hH -
              (groundEnergy (toMatrix n H) hH₀ + ((R n ε H).2.2.2 : ℝ)) / ((R n ε H).2.2.1 : ℝ)| ≤
            (ε : ℝ) / ((R n ε H).2.2.1 : ℝ)

/-! ## The map -/

section Map

variable (R : ℕ → ℚ → PauliHam → ℕ × List LocalTerm × ℚ × ℚ) (V : VerifierData)

/-- **Reduced instance.** The locality reducer applied to the Feynman–Kitaev Pauli Hamiltonian of
the amplified verifier at accuracy $(B - A)/4$. -/
noncomputable def reducedInstance (x : List Bool) : ℕ × List LocalTerm × ℚ × ℚ :=
  R (V.fkQubits x) (V.accuracy x) (V.fkHam x)

/-- **Yes-threshold of the output.** $a' = (A + \tau + \varepsilon)/\sigma$. -/
noncomputable def yesBound (x : List Bool) : ℚ :=
  (V.lowThreshold x + (reducedInstance R V x).2.2.2 + V.accuracy x) / (reducedInstance R V x).2.2.1

/-- **No-threshold of the output.** $b' = (B + \tau - \varepsilon)/\sigma$. -/
noncomputable def noBound (x : List Bool) : ℚ :=
  (V.highThreshold x + (reducedInstance R V x).2.2.2 - V.accuracy x) / (reducedInstance R V x).2.2.1

/-- **Output instance.** The number of qubits and the terms of the reduced instance, followed by
$\lceil 1/(b' - a') \rceil$ zero terms, and the encoded thresholds $a'$ and $b'$. -/
noncomputable def hardInstance (x : List Bool) : ℕ × List LocalTerm × RatEnc × RatEnc :=
  ((reducedInstance R V x).1,
    (reducedInstance R V x).2.1 ++
      List.replicate (padCount (noBound R V x - yesBound R V x)) zeroTerm,
    ratEncOfRat (yesBound R V x), ratEncOfRat (noBound R V x))

/-- **The hardness map.** The bitstring encoding of the output instance. -/
noncomputable def hardRedWith (x : List Bool) : List Bool := bitEncode (hardInstance R V x)

end Map

-- From the reducer estimate, an upper bound on the ground energy gives an upper bound.
private theorem le_of_abs_sub_div_le {E E' g τ ε σ : ℝ} (hσ : 0 < σ)
    (h : |E' - (E + τ) / σ| ≤ ε / σ) (hE : E ≤ g) : E' ≤ (g + τ + ε) / σ := by
  have h1 := (abs_le.mp h).2
  have h2 : (E + τ) / σ ≤ (g + τ) / σ := div_le_div_of_nonneg_right (by linarith) hσ.le
  rw [add_div (g + τ) ε σ]
  linarith

-- From the reducer estimate, a lower bound on the ground energy gives a lower bound.
private theorem ge_of_abs_sub_div_le {E E' g τ ε σ : ℝ} (hσ : 0 < σ)
    (h : |E' - (E + τ) / σ| ≤ ε / σ) (hE : g ≤ E) : (g + τ - ε) / σ ≤ E' := by
  have h1 := (abs_le.mp h).1
  have h2 : (g + τ) / σ ≤ (E + τ) / σ := div_le_div_of_nonneg_right (by linarith) hσ.le
  rw [sub_div (g + τ) ε σ]
  linarith

section Correctness

variable {R : ℕ → ℚ → PauliHam → ℕ × List LocalTerm × ℚ × ℚ} {V : VerifierData}
  {Yes No : Set (List Bool)}

/-- **The output satisfies the promise format.** For a locality reducer and verifier data
deciding a promise problem, for every input $x$, every output term is valid on the output number
of qubits, the output gap satisfies $b' - a' \ge 1/(m + 1)$ for the number $m$ of output terms,
and the Hamiltonian of the output terms is that of the reduced instance. -/
theorem hardInstance_format (hR : IsLocalityReducer R) (hV : V.Decides Yes No) (x : List Bool) :
    (∀ term ∈ (hardInstance R V x).2.1, localTermValid (hardInstance R V x).1 term) ∧
    (1 : ℚ) / (((hardInstance R V x).2.1.length : ℚ) + 1) ≤
      toRat (hardInstance R V x).2.2.2 - toRat (hardInstance R V x).2.2.1 ∧
    hamiltonian (hardInstance R V x).1 (hardInstance R V x).2.1 =
      hamiltonian (reducedInstance R V x).1 (reducedInstance R V x).2.1 := by
  obtain ⟨hValid, hW, -, hlt, -, -⟩ := VerifierData.fk_spec hV
  obtain ⟨h2, hval, hσ, -⟩ :=
    hR (V.fkQubits x) (V.accuracy x) (V.fkHam x) (hValid x) (hW x) (V.accuracy_pos hV x)
  have hgap : 0 < noBound R V x - yesBound R V x := by
    have hlt' := hlt x
    unfold noBound yesBound
    rw [← sub_div]
    refine div_pos ?_ hσ
    unfold VerifierData.accuracy
    linarith
  refine ⟨fun term hterm => ?_, ?_, hamiltonian_append_replicate_zeroTerm _ _ _⟩
  · rcases List.mem_append.mp hterm with h | h
    · exact hval term h
    · rw [List.eq_of_mem_replicate h]
      exact localTermValid_zeroTerm h2
  · simp only [hardInstance, toRat_ratEncOfRat, List.length_append, List.length_replicate,
      Nat.cast_add]
    exact one_div_le_of_padCount hgap _

/-- **Yes-instances map to yes-instances.** For a locality reducer and verifier data deciding a
promise problem, the hardness map sends every yes-instance to a yes-instance of the 2-local
Hamiltonian problem. -/
theorem hardRedWith_mem_localHamYes (hR : IsLocalityReducer R) (hV : V.Decides Yes No)
    {x : List Bool} (hx : x ∈ Yes) : hardRedWith R V x ∈ LocalHamYes := by
  obtain ⟨hValid, hW, hH₀, -, hlow, -⟩ := VerifierData.fk_spec hV
  obtain ⟨-, -, hσ, hH, hE⟩ :=
    hR (V.fkQubits x) (V.accuracy x) (V.fkHam x) (hValid x) (hW x) (V.accuracy_pos hV x)
  obtain ⟨hval, hgap, hham⟩ := hardInstance_format hR hV x
  refine ⟨(hardInstance R V x).1, (hardInstance R V x).2.1, (hardInstance R V x).2.2.1,
    (hardInstance R V x).2.2.2, bitDecode_bitEncode _, hval, hgap, by rw [hham]; exact hH, ?_⟩
  rw [groundEnergy_congr hham _ hH]
  have hσR : (0 : ℝ) < ((reducedInstance R V x).2.2.1 : ℝ) := by exact_mod_cast hσ
  have h := le_of_abs_sub_div_le hσR (hE (hH₀ x)) (hlow x hx (hH₀ x))
  have hb : ((toRat (hardInstance R V x).2.2.1 : ℚ) : ℝ) =
      (((V.lowThreshold x : ℚ) : ℝ) + ((reducedInstance R V x).2.2.2 : ℝ) + (V.accuracy x : ℝ)) /
        ((reducedInstance R V x).2.2.1 : ℝ) := by
    simp only [hardInstance, toRat_ratEncOfRat, yesBound]
    push_cast
    ring
  rw [hb]
  exact h

/-- **No-instances map to no-instances.** For a locality reducer and verifier data deciding a
promise problem, the hardness map sends every no-instance to a no-instance of the 2-local
Hamiltonian problem. -/
theorem hardRedWith_mem_localHamNo (hR : IsLocalityReducer R) (hV : V.Decides Yes No)
    {x : List Bool} (hx : x ∈ No) : hardRedWith R V x ∈ LocalHamNo := by
  obtain ⟨hValid, hW, hH₀, -, -, hhigh⟩ := VerifierData.fk_spec hV
  obtain ⟨-, -, hσ, hH, hE⟩ :=
    hR (V.fkQubits x) (V.accuracy x) (V.fkHam x) (hValid x) (hW x) (V.accuracy_pos hV x)
  obtain ⟨hval, hgap, hham⟩ := hardInstance_format hR hV x
  refine ⟨(hardInstance R V x).1, (hardInstance R V x).2.1, (hardInstance R V x).2.2.1,
    (hardInstance R V x).2.2.2, bitDecode_bitEncode _, hval, hgap, by rw [hham]; exact hH, ?_⟩
  rw [groundEnergy_congr hham _ hH]
  have hσR : (0 : ℝ) < ((reducedInstance R V x).2.2.1 : ℝ) := by exact_mod_cast hσ
  have h := ge_of_abs_sub_div_le hσR (hE (hH₀ x)) (hhigh x hx (hH₀ x))
  have hb : ((toRat (hardInstance R V x).2.2.2 : ℚ) : ℝ) =
      (((V.highThreshold x : ℚ) : ℝ) + ((reducedInstance R V x).2.2.2 : ℝ) - (V.accuracy x : ℝ)) /
        ((reducedInstance R V x).2.2.1 : ℝ) := by
    simp only [hardInstance, toRat_ratEncOfRat, noBound]
    push_cast
    ring
  rw [hb]
  exact h

/-- **Reduction from a polynomial-time hardness map.** For a locality reducer and verifier data
deciding a promise problem, if the hardness map is polynomial-time computable, the promise
problem reduces to the 2-local Hamiltonian problem. -/
theorem promiseReduces_of_isPolyTime_hardRedWith (hR : IsLocalityReducer R)
    (hV : V.Decides Yes No) (hpt : IsPolyTime (hardRedWith R V)) :
    PromiseReduces Yes No LocalHamYes LocalHamNo :=
  ⟨hardRedWith R V, hpt, fun _ hx => hardRedWith_mem_localHamYes hR hV hx,
    fun _ hx => hardRedWith_mem_localHamNo hR hV hx⟩

end Correctness

end Cslib.Complexity.Classes.QMA.Hardness
