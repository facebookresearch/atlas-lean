/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalHamiltonianInQMA.ProductState
public import CSLibExt.Computability.Complexity.QMA.LocalHamiltonianInQMA.Verifier

/-!
# Acceptance of the 2-local Hamiltonian verifier

Let an input $x$ of length $n$ encode $T \le n$ valid 2-local terms on $n_0$ qubits and thresholds
$a$ and $b$, let $H$ be the Hamiltonian of the terms relabeled to the touched qubits, on the
$2n + 2$ witness qubits, and let $\mu$ be the clamped midpoint of $a$ and $b$. For every unit
witness $\psi$ the verifier accepts with probability
$$\frac12 - \frac{1}{2^K 2^R} S, \qquad
  \Bigl| S - \frac{2^R}{2} \bigl(\langle \psi | H | \psi \rangle - \mu\bigr) \Bigr|
  \le 8 T + \frac12$$
(`acceptProb_lhCircuit`): each of the at most $16 T$ term tests contributes its Pauli
coefficient times $2^R / 2$ up to a rounding error of $1/2$, and the bias tests contribute
$-2^R \mu / 2$ up to $1/2$.

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; T. Morimae, D. Nagaj and N. Schuch, Quantum proofs can
be verified using only single-qubit measurements, Physical Review A 93 (2016), 022326
(arXiv:1510.06789), Section IV.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalHamiltonian

set_option autoImplicit false

open scoped Matrix ComplexOrder
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA.EnergyTest

/-! ### Sums over labels and lists -/

theorem sum_pi_two (g : (Fin 2 → ZMod 2) → ℝ) :
    ∑ a, g a = (bitPairs.map fun v => g (labelBits v)).sum := by
  rw [← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type]
  change ∑ x : Fin 2, ∑ y : Fin 2, g ![x, y] = _
  simp [Fin.sum_univ_two, bitPairs, labelBits, zbit,
    MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes.bit]
  simp only [add_assoc]
  rfl

/-- **Sums over the sixteen labels.** -/
theorem sum_pauliLabels (g : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) → ℝ) :
    ∑ a, ∑ b, g a b = (pauliLabels.map fun l => g (labelBits l.1) (labelBits l.2)).sum := by
  simp only [sum_pi_two]
  simp [pauliLabels, bitPairs]
  ring

theorem abs_sum_sub_le {ι : Type*} (l : List ι) (u v : ι → ℝ) (B : ℝ)
    (h : ∀ i ∈ l, |u i - v i| ≤ B) :
    |(l.map u).sum - (l.map v).sum| ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h i List.mem_cons_self
    have h2 := ih fun j hj => h j (List.mem_cons_of_mem i hj)
    calc |u i + (l.map u).sum - (v i + (l.map v).sum)|
        = |(u i - v i) + ((l.map u).sum - (l.map v).sum)| := by ring_nf
      _ ≤ |u i - v i| + |(l.map u).sum - (l.map v).sum| := abs_add_le _ _
      _ ≤ B + l.length * B := add_le_add h1 h2
      _ = ((l.length + 1 : ℕ) : ℝ) * B := by push_cast; ring

/-! ### Test values -/

/-- **Value of a test.** $\sigma w / 2 \cdot \langle \varphi | P | \varphi \rangle$ for a test of
sign $\sigma$, weight $w$ and Pauli string $P$: the summand of the acceptance identity of the
energy test. -/
noncomputable def testValue {N : ℕ} (φ : Fin (2 ^ N) → ℂ) (T : PauliTest) : ℝ :=
  PauliTest.sign T * (PauliTest.weight T : ℝ) / 2 *
    pauliExpect (PauliTest.addr T) (PauliTest.xBits T) (PauliTest.zBits T) φ

theorem sign_coeffTest (R q₁ q₂ : ℕ) (lab : (Bool × Bool) × (Bool × Bool)) (c : ℚ) :
    PauliTest.sign (coeffTest R q₁ q₂ lab c) = if c < 0 then -1 else 1 := by
  simp [PauliTest.sign, coeffTest]

section Values

variable (x : List Bool) {M a₁ : ℕ} (ψ : Fin (2 ^ M) → ℂ)

/-- **Witness state of the verifier.** The input, the witness and clean work ancillas. -/
noncomputable abbrev workState : Fin (2 ^ (x.length + M + a₁)) → ℂ :=
  tensorProd (tensorProd (basisState x) ψ) (zeroState a₁)

theorem sqNorm_workState (hψ : sqNorm ψ = 1) : sqNorm (workState (a₁ := a₁) x ψ) = 1 := by
  rw [sqNorm_tensorProd, sqNorm_tensorProd, sqNorm_basisState, sqNorm_zeroState, hψ]
  ring

/-- **One term test.** A test of a label at the witness qubits $n + i$ and $n + j$ with
coefficient $c$, $|c| \le 1$, has value $c \, 2^R / 2 \cdot \langle \psi | P | \psi \rangle$ up
to $1/2$, where $P$ is the label at the qubits $i$ and $j$. -/
theorem testValue_coeffTest_err (hψ : sqNorm ψ = 1) {i j : ℕ} (hi : i < M) (hj : j < M)
    (hij : i ≠ j) (R : ℕ) (lab : (Bool × Bool) × (Bool × Bool)) {c : ℚ} (hc : |c| ≤ 1) :
    |testValue (workState (a₁ := a₁) x ψ) (coeffTest R (x.length + i) (x.length + j) lab c) -
        2 ^ R / 2 * ((c : ℝ) * pauliExpect ![i, j] (labelBits lab.1) (labelBits lab.2) ψ)| ≤
      1 / 2 := by
  have hinj : Function.Injective (![i, j] : Fin 2 → ℕ) := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp_all
  have hlt : ∀ q, (![i, j] : Fin 2 → ℕ) q < M := by
    intro q
    fin_cases q <;> simpa
  have hE : |pauliExpect ![i, j] (labelBits lab.1) (labelBits lab.2) ψ| ≤ 1 := by
    have := abs_pauliExpect_le hinj hlt (labelBits lab.1) (labelBits lab.2) ψ
    rwa [hψ] at this
  have hw : min (coeffWeight R c) (2 ^ R) = coeffWeight R c :=
    min_eq_left (coeffWeight_le_two_pow hc)
  have hval : testValue (workState (a₁ := a₁) x ψ)
      (coeffTest R (x.length + i) (x.length + j) lab c) =
      (if c < 0 then (-1 : ℝ) else 1) * (coeffWeight R c : ℝ) / 2 *
        pauliExpect ![i, j] (labelBits lab.1) (labelBits lab.2) ψ := by
    unfold testValue
    rw [sign_coeffTest]
    have hweight : PauliTest.weight (coeffTest R (x.length + i) (x.length + j) lab c) =
        coeffWeight R c := hw
    rw [hweight]
    exact congrArg _ (pauliExpect_inputWitnessZero x hi hj _ _ ψ)
  rw [hval]
  set E := pauliExpect ![i, j] (labelBits lab.1) (labelBits lab.2) ψ
  have h1 := coeffWeight_err R c
  have heq : (if c < 0 then (-1 : ℝ) else 1) * (coeffWeight R c : ℝ) / 2 * E -
      2 ^ R / 2 * ((c : ℝ) * E) =
      ((if c < 0 then (-1 : ℝ) else 1) * (coeffWeight R c : ℝ) - 2 ^ R * (c : ℝ)) * E / 2 := by
    ring
  rw [heq, abs_div, abs_mul, abs_two]
  have : |(if c < 0 then (-1 : ℝ) else 1) * (coeffWeight R c : ℝ) - 2 ^ R * (c : ℝ)| * |E| ≤ 1 :=
    calc _ ≤ 1 * 1 := mul_le_mul h1 hE (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  linarith

/-- **The tests of one term.** For a valid term with distinct qubits whose ranks are below $M$, the
values of its sixteen tests add up to $2^R / 2$ times the energy of the relabeled term, up to
$8$. -/
theorem sum_termTests_err (hψ : sqNorm ψ = 1) {n₀ : ℕ} (L : List ℕ) {t : LocalTerm}
    (hv : localTermValid n₀ t) (hi : qubitRank L t.1 < M) (hj : qubitRank L t.2.1 < M)
    (hij : qubitRank L t.1 ≠ qubitRank L t.2.1) (R : ℕ) :
    |((termTests x.length R L t).map (testValue (workState (a₁ := a₁) x ψ))).sum -
        2 ^ R / 2 * (star ψ ⬝ᵥ (embedTerm M (compressTerm L t) *ᵥ ψ)).re| ≤ 8 := by
  have hne : t.1 ≠ t.2.1 := fun h => hij (by rw [h])
  have hv' : localTermValid n₀ (t.1, t.2.1, t.2.2) := hv
  have hbd := (termPauliCoeff_bounds_of_valid hv').2.1
  have hE : (star ψ ⬝ᵥ (embedTerm M (compressTerm L t) *ᵥ ψ)).re =
      (pauliLabels.map fun lab =>
        ((termPauliCoeff t.2.2 (labelBits lab.1) (labelBits lab.2) : ℚ) : ℝ) *
          pauliExpect ![qubitRank L t.1, qubitRank L t.2.1] (labelBits lab.1)
            (labelBits lab.2) ψ).sum := by
    rw [show compressTerm L t = (qubitRank L t.1, qubitRank L t.2.1, t.2.2) from rfl,
      re_star_dotProduct_embedTerm_mulVec M _ _ hv.2.2.2.2.1.isHermitian ψ]
    exact sum_pauliLabels fun α β => ((termPauliCoeff t.2.2 α β : ℚ) : ℝ) *
      pauliExpect ![qubitRank L t.1, qubitRank L t.2.1] α β ψ
  unfold termTests
  rw [ite_eq_right hne, List.map_map, hE, ← List.sum_map_mul_left]
  refine (abs_sum_sub_le _ _ _ (1 / 2) fun lab _ => ?_).trans ?_
  · exact testValue_coeffTest_err x ψ hψ hi hj hij R lab ((hbd _ _).trans (by norm_num))
  · norm_num [pauliLabels, bitPairs]

/-- **The tests of all terms.** For valid terms whose touched qubits number at most $M$, the
values of the tests of the terms of a sublist add up to $2^R / 2$ times the energy of the
relabeled sublist, up to $8$ per term. -/
theorem sum_flatMap_termTests_err (hψ : sqNorm ψ = 1) {n₀ : ℕ} {terms : List LocalTerm}
    (hvalid : ∀ t ∈ terms, localTermValid n₀ t) (hM : 2 * terms.length ≤ M) (R : ℕ) :
    ∀ ts : List LocalTerm, (∀ t ∈ ts, t ∈ terms) →
      |((ts.flatMap (termTests x.length R (touchedQubits terms))).map
          (testValue (workState (a₁ := a₁) x ψ))).sum -
        2 ^ R / 2 * (star ψ ⬝ᵥ (hamiltonian M (ts.map (compressTerm (touchedQubits terms))) *ᵥ
          ψ)).re| ≤ 8 * ts.length := by
  intro ts
  induction ts with
  | nil =>
    intro _
    simp [hamiltonian_nil]
  | cons t ts ih =>
    intro hts
    have ht := hts t List.mem_cons_self
    have hi : t.1 ∈ touchedQubits terms := mem_touchedQubits.mpr ⟨t, ht, Or.inl rfl⟩
    have hj : t.2.1 ∈ touchedQubits terms := mem_touchedQubits.mpr ⟨t, ht, Or.inr rfl⟩
    have hri := qubitRank_lt_two_mul hi
    have hrj := qubitRank_lt_two_mul hj
    have hij : qubitRank (touchedQubits terms) t.1 ≠ qubitRank (touchedQubits terms) t.2.1 :=
      fun h => (hvalid t ht).1.ne (qubitRank_injOn hi hj h)
    have h1 := sum_termTests_err (a₁ := a₁) x ψ hψ (touchedQubits terms) (hvalid t ht)
      (by omega) (by omega) hij R
    have h2 := ih fun t' ht' => hts t' (List.mem_cons_of_mem t ht')
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, hamiltonian_cons,
      Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    set A := ((termTests x.length R (touchedQubits terms) t).map
      (testValue (workState (a₁ := a₁) x ψ))).sum
    set B := ((ts.flatMap (termTests x.length R (touchedQubits terms))).map
      (testValue (workState (a₁ := a₁) x ψ))).sum
    set e₁ := (star ψ ⬝ᵥ (embedTerm M (compressTerm (touchedQubits terms) t) *ᵥ ψ)).re
    set e₂ := (star ψ ⬝ᵥ (hamiltonian M (ts.map (compressTerm (touchedQubits terms))) *ᵥ ψ)).re
    calc |A + B - 2 ^ R / 2 * (e₁ + e₂)| = |(A - 2 ^ R / 2 * e₁) + (B - 2 ^ R / 2 * e₂)| := by
          congr 1
          ring
      _ ≤ |A - 2 ^ R / 2 * e₁| + |B - 2 ^ R / 2 * e₂| := abs_add_le _ _
      _ ≤ 8 + 8 * ts.length := add_le_add h1 h2
      _ = 8 * ((t :: ts).length : ℕ) := by
          simp only [List.length_cons]
          push_cast
          ring

/-- **The bias tests.** Their values add up to $\sigma w / 2$, where $w$ is the weight of $-\mu$
and $\sigma$ its sign. -/
theorem sum_biasTests (hψ : sqNorm ψ = 1) (R : ℕ) (μ : ℚ) :
    ((biasTests x.length R μ).map (testValue (workState (a₁ := a₁) x ψ))).sum =
      (if -μ < 0 then (-1 : ℝ) else 1) * (coeffWeight R (-μ) : ℝ) / 2 := by
  have h0 : (![zbit false, zbit false] : Fin 2 → ZMod 2) = 0 := by
    funext i
    fin_cases i <;> rfl
  have hval : ∀ (neg : Bool) (w : ℕ), testValue (workState (a₁ := a₁) x ψ)
      (biasTest x.length neg w) = (if neg = true then (-1 : ℝ) else 1) * (w : ℝ) / 2 := by
    intro neg w
    have hx : PauliTest.xBits (biasTest x.length neg w) = 0 := h0
    have hz : PauliTest.zBits (biasTest x.length neg w) = 0 := h0
    unfold testValue
    rw [hx, hz, pauliExpect_zero_zero, sqNorm_workState x ψ hψ, mul_one]
    rfl
  unfold biasTests
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    nsmul_eq_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hval,
    decide_eq_true_eq]
  have hdm : ((coeffWeight R (-μ) / 2 ^ R : ℕ) : ℝ) * 2 ^ R +
      ((coeffWeight R (-μ) % 2 ^ R : ℕ) : ℝ) = coeffWeight R (-μ) := by
    exact_mod_cast Nat.div_add_mod' (coeffWeight R (-μ)) (2 ^ R)
  push_cast
  rw [← hdm]
  ring

end Values

/-- **Fin sums of tests are list sums.** -/
theorem sum_fin_testValue {N : ℕ} (φ : Fin (2 ^ N) → ℂ) (L : List PauliTest) :
    ∑ i : Fin L.length, (PauliTest.sign (L.get i) * (PauliTest.weight (L.get i) : ℝ) / 2) *
        pauliExpect (PauliTest.addr (L.get i)) (PauliTest.xBits (L.get i))
          (PauliTest.zBits (L.get i)) φ = (L.map (testValue φ)).sum := by
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem L (testValue φ)

/-- **Acceptance of the verifier as an energy estimate.** Let an input $x$ of length $n$ carry a
list of $T \le n$ terms, each valid on $n_0$ qubits, and thresholds $a$ and $b$; let $M = 2n + 2$
and $A = 38 n + 23$. For every unit witness $\psi$ on $M$ qubits, the verifier accepts with
probability $1/2 - S / (2^K 2^R)$ for a real number $S$ with
$|S - \frac{2^R}{2} (\langle \psi | H | \psi \rangle - \mu)| \le 8 T + \frac12$, where $H$ is the
Hamiltonian on $M$ qubits of the terms relabeled to the touched qubits and $\mu$ is the clamped
midpoint of $a$ and $b$. -/
theorem acceptProb_lhCircuit {x : List Bool} {n₀ : ℕ} {terms : List LocalTerm} (a b : RatEnc)
    (hvalid : ∀ t ∈ terms, localTermValid n₀ t) (hT : terms.length ≤ x.length) {M A : ℕ}
    (hM : M = witnessCount x.length) (hA : A = ancillaCount x.length) (ψ : Fin (2 ^ M) → ℂ)
    (hψ : sqNorm ψ = 1) :
    ∃ S : ℝ, acceptProb (applyCircuit (x.length + M + A) (lhCircuit x.length terms a b)
        (initState x M A ψ)) =
        1 / 2 - (1 / (2 ^ indexBits x.length * 2 ^ weightBits x.length)) * S ∧
      |S - 2 ^ weightBits x.length / 2 *
          ((star ψ ⬝ᵥ (hamiltonian M (terms.map (compressTerm (touchedQubits terms))) *ᵥ ψ)).re -
            ((biasMid terms.length a b : ℚ) : ℝ))| ≤ 8 * terms.length + 1 / 2 := by
  subst hM hA
  rw [acceptProb_initState_split x (register_eq x.length)]
  have hlen : (lhTests x.length terms a b).length ≤ 2 ^ indexBits x.length := by
    have h1 := length_lhTests_le x.length terms a b
    have h2 := labelBound_lt_two_pow x.length
    unfold labelBound at h2
    omega
  have hψE0 : ∀ s, (∃ q ∈ ancQubit x.length :: flagQubit x.length :: poolQubits x.length,
      qBit q s.val = 1) → workState (a₁ := extraCount x.length) x ψ s = 0 := by
    rintro s ⟨q, hq, h1⟩
    refine tensorProd_zeroState_eq_zero_of_qBit _ s ?_ h1
    simp only [ancQubit, flagQubit, poolQubits, List.mem_cons, List.mem_map,
      List.mem_range] at hq
    rcases hq with rfl | rfl | ⟨i, -, rfl⟩ <;> omega
  unfold lhCircuit
  rw [acceptProb_energyTestCircuit (layoutOK x.length) _ (testOK_lhTests hT a b) hlen _
    (sqNorm_workState x ψ hψ) hψE0, sum_fin_testValue]
  refine ⟨_, rfl, ?_⟩
  unfold lhTests
  rw [List.map_append, List.sum_append, sum_biasTests x ψ hψ]
  have h1 := sum_flatMap_termTests_err (a₁ := extraCount x.length) x ψ hψ hvalid
    (by unfold witnessCount; omega) (weightBits x.length) terms fun _ ht => ht
  have h2 := coeffWeight_err (weightBits x.length) (-biasMid terms.length a b)
  set A := ((terms.flatMap (termTests x.length (weightBits x.length) (touchedQubits terms))).map
    (testValue (workState (a₁ := extraCount x.length) x ψ))).sum
  set e := (star ψ ⬝ᵥ (hamiltonian (witnessCount x.length)
    (terms.map (compressTerm (touchedQubits terms))) *ᵥ ψ)).re
  set σ : ℝ := if -biasMid terms.length a b < 0 then -1 else 1
  set W : ℝ := (coeffWeight (weightBits x.length) (-biasMid terms.length a b) : ℝ)
  set μ : ℝ := ((biasMid terms.length a b : ℚ) : ℝ)
  have hμ : (((-biasMid terms.length a b : ℚ)) : ℝ) = -μ := by push_cast; rfl
  rw [hμ] at h2
  calc |A + σ * W / 2 - 2 ^ weightBits x.length / 2 * (e - μ)| =
        |(A - 2 ^ weightBits x.length / 2 * e) +
          (σ * W - 2 ^ weightBits x.length * -μ) / 2| := by
        congr 1
        ring
    _ ≤ |A - 2 ^ weightBits x.length / 2 * e| +
          |(σ * W - 2 ^ weightBits x.length * -μ) / 2| := abs_add_le _ _
    _ ≤ 8 * terms.length + 1 / 2 := by
        rw [abs_div, abs_two]
        have : |σ * W - 2 ^ weightBits x.length * -μ| / 2 ≤ 1 / 2 := by linarith
        linarith

end Cslib.Complexity.Classes.QMA.LocalHamiltonian
