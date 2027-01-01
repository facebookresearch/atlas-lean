/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.Hamiltonian
public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.PauliFormLocal

/-!
# The Feynman–Kitaev Hamiltonian as a list of weighted Pauli strings

For an input $x$, a witness register of $m$ qubits, $a$ ancilla qubits and a gate list
$g_1, \dots, g_T$ on $N = |x| + m + a$ system qubits, the list of pairs (rational coefficient,
Pauli string) computed here is an exact Pauli expansion of the Feynman–Kitaev Hamiltonian on the
$N + T$ qubits of system and clock. Each term of the Hamiltonian is the embedding of a local
operator with Gaussian-rational entries, built from the encoded gate entries by rational
arithmetic, and its Pauli expansion is the one of `PauliFormLocal`.

* `toMatrix_fkPauliTerms`: if every gate acts on qubits $i < j < N$ and $T \ge 1$, the matrix of
  the list is the Feynman–Kitaev Hamiltonian. Unitarity of the gates is not needed.
* `valid_fkPauliTerms`, `weightLE_fkPauliTerms`: under the same hypotheses every string lists
  distinct qubits below $N + T$; every string lists at most $5$ qubits.
* `length_fkPauliTerms_le`: there are at most $16(|x| + a + T + 1) + 1024\, T$ strings.
* `normBound_fkPauliTerms_le`: the sum of the absolute values of the coefficients is at most
  $|x| + a + T + 1 + \sum_t (4 + L_1(g_t))$, where $L_1(g)$ is the sum of the absolute values of
  the real and imaginary parts of the $16$ entries of $g$; for unitary gates it is at most
  $|x| + a + 37\, T + 1$ (`normBound_fkPauliTerms_le_of_wellFormed`).
* `exists_int_coeff_fkPauliTerms`: every coefficient is $z / (64 D)$ for an integer $z$ with
  $|z| \le 64 D B$, where $D$ is the product of the denominators of the encoded gate entries and
  $B$ is the bound above; hence the bit size of every coefficient is linear in the bit size of
  the gate entries plus the logarithm of $|x| + a + T$.

## References

* A. Yu. Kitaev, A. H. Shen and M. N. Vyalyi, *Classical and Quantum Computation*, American
  Mathematical Society, 2002, Section 14.4.
* J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*,
  SIAM J. Comput. 35 (2006), 1070-1097, arXiv:quant-ph/0406180, Section 2.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.FeynmanKitaev.PauliForm

set_option autoImplicit false

open scoped Matrix BigOperators
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.LocalityReduction (PauliString PauliHam Valid WeightLE normBound
  normBound_append normBound_flatMap abs_le_normBound toMatrix toMatrix_append toMatrix_flatMap)

/-! ## Local operators of the terms -/

/-- **Encoded entry of a gate.** The pair of encoded rationals at row $y$ and column $z$ of the
$4 \times 4$ matrix of a gate, rows and columns indexed by bit vectors $(y_0, y_1)$, with the
default $0$ for a missing entry. -/
def gateEntry (g : QGate) (y z : Fin 2 → ZMod 2) : RatEnc × RatEnc :=
  g.2.2.getD (qIdx2 (bitPairEquiv y) * 4 + qIdx2 (bitPairEquiv z)) ((false, 0, 1), (false, 0, 1))

/-- **Gate as a Gaussian-rational operator.** -/
def gateG (g : QGate) : GaussLocal 2 :=
  fun y z => (toRat (gateEntry g y z).1, toRat (gateEntry g y z).2)

theorem gaussMatrix_gateG (g : QGate) : gaussMatrix (gateG g) = gateLocal g :=
  rfl

/-- **Local transition operator.** For a two-qubit operator $U$ and window patterns $p$, $p'$,
the operator $\frac12 \bigl(I \otimes (|p\rangle\langle p| + |p'\rangle\langle p'|) -
U \otimes |p\rangle\langle p'| - U^\dagger \otimes |p'\rangle\langle p|\bigr)$. -/
def transitionG {l : ℕ} (U : GaussLocal 2) (p p' : Fin l → ZMod 2) : GaussLocal (2 + l) :=
  smulG (1 / 2) (subG (subG (kronG (oneG 2) (addG (outerG p p) (outerG p' p')))
    (kronG U (outerG p p'))) (kronG (conjTG U) (outerG p' p)))

/-- **Local operator of a clock penalty term.** -/
def clockG : GaussLocal (0 + 2) := kronG (oneG 0) (outerG ![0, 1] ![0, 1])

/-- **Local operator of an input term.** -/
def inputG (b : Bool) : GaussLocal (1 + 1) :=
  kronG (outerG ![if b then 0 else 1] ![if b then 0 else 1]) (outerG ![0] ![0])

/-- **Local operator of the output term.** -/
def outputG : GaussLocal (1 + 1) := kronG (outerG ![0] ![0]) (outerG ![1] ![1])

/-- **Local operator of a propagation term.** -/
def propG (T t : ℕ) (g : QGate) : GaussLocal (2 + (clockWindow T t).length) :=
  transitionG (gateG g) (clockPattern T t t) (clockPattern T t (t - 1))

theorem gaussMatrix_clockG :
    gaussMatrix clockG = localKron 1 (localOuter ![0, 1] ![0, 1]) := by
  rw [clockG, gaussMatrix_kronG, gaussMatrix_oneG, gaussMatrix_outerG]

theorem gaussMatrix_inputG (b : Bool) :
    gaussMatrix (inputG b) = localKron (localOuter ![if b then 0 else 1] ![if b then 0 else 1])
      (localOuter ![0] ![0]) := by
  rw [inputG, gaussMatrix_kronG, gaussMatrix_outerG, gaussMatrix_outerG]

theorem gaussMatrix_outputG :
    gaussMatrix outputG = localKron (localOuter ![0] ![0]) (localOuter ![1] ![1]) := by
  rw [outputG, gaussMatrix_kronG, gaussMatrix_outerG, gaussMatrix_outerG]

theorem gaussMatrix_propG (T t : ℕ) (g : QGate) : gaussMatrix (propG T t g) = propLocal T t g := by
  rw [propG, transitionG, gaussMatrix_smulG, gaussMatrix_subG, gaussMatrix_subG,
    gaussMatrix_kronG, gaussMatrix_kronG, gaussMatrix_kronG, gaussMatrix_oneG, gaussMatrix_addG,
    gaussMatrix_outerG, gaussMatrix_outerG, gaussMatrix_outerG, gaussMatrix_outerG,
    gaussMatrix_conjTG, gaussMatrix_gateG, propLocal]
  congr 1
  push_cast
  ring

/-! ## Hermiticity of the local operators -/

theorem localKron_localOuter_isHermitian {k l : ℕ} (p : Fin k → ZMod 2) (q : Fin l → ZMod 2) :
    (localKron (localOuter p p) (localOuter q q)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [localKron_conjTranspose, localOuter_conjTranspose, localOuter_conjTranspose]

theorem localKron_one_localOuter_isHermitian {k l : ℕ} (q : Fin l → ZMod 2) :
    (localKron (1 : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) (localOuter q q)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [localKron_conjTranspose, localOuter_conjTranspose, Matrix.conjTranspose_one]

/-- **The local propagation operator is Hermitian**, for every gate. -/
theorem propLocal_isHermitian (T t : ℕ) (g : QGate) : (propLocal T t g).IsHermitian := by
  unfold Matrix.IsHermitian propLocal
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, localKron_conjTranspose,
    Matrix.conjTranspose_add, Matrix.conjTranspose_one, localOuter_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  have h : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [h]
  congr 1
  abel

/-! ## Exactness of the terms -/

theorem toMatrix_localPauliHam_clock {N T r : ℕ} (hr : r + 1 < T) :
    toMatrix (N + T) (localPauliHam (prodAddr N (![] : Fin 0 → ℕ) ![r, r + 1]) clockG) =
      clockTerm N T r := by
  rw [toMatrix_localPauliHam (clockTerm_support hr).1 (clockTerm_support hr).2,
    gaussMatrix_clockG]
  · rfl
  · rw [gaussMatrix_clockG]
    exact localKron_one_localOuter_isHermitian _

theorem toMatrix_localPauliHam_input {N T q : ℕ} (hq : q < N) (hT : 1 ≤ T) (b : Bool) :
    toMatrix (N + T) (localPauliHam (prodAddr N ![q] ![0]) (inputG b)) = inputTerm N T q b := by
  rw [toMatrix_localPauliHam (inputTerm_support hq hT).1 (inputTerm_support hq hT).2,
    gaussMatrix_inputG]
  · rfl
  · rw [gaussMatrix_inputG]
    exact localKron_localOuter_isHermitian _ _

theorem toMatrix_localPauliHam_output {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) :
    toMatrix (N + T) (localPauliHam (prodAddr N ![0] ![T - 1]) outputG) = outputTerm N T := by
  rw [toMatrix_localPauliHam (outputTerm_support hN hT).1 (outputTerm_support hN hT).2,
    gaussMatrix_outputG]
  · rfl
  · rw [gaussMatrix_outputG]
    exact localKron_localOuter_isHermitian _ _

/-- **Support of a propagation term**, from the qubit bounds of the gate alone. -/
theorem prop_support {N T t : ℕ} {g : QGate} (hg : g.1 < g.2.1 ∧ g.2.1 < N) (ht : 1 ≤ t)
    (htT : t ≤ T) :
    Function.Injective (prodAddr N (gateAddr g) (windowAddr T t)) ∧
      ∀ i, prodAddr N (gateAddr g) (windowAddr T t) i < N + T := by
  have hlt : ∀ i, gateAddr g i < N := fun i => by
    fin_cases i <;> simp [gateAddr] <;> omega
  exact ⟨prodAddr_injective (gateAddr_injective hg.1) (windowAddr_injective ht) hlt,
    prodAddr_lt hlt (windowAddr_lt ht htT)⟩

theorem toMatrix_localPauliHam_prop {N T t : ℕ} {g : QGate} (hg : g.1 < g.2.1 ∧ g.2.1 < N)
    (ht : 1 ≤ t) (htT : t ≤ T) :
    toMatrix (N + T) (localPauliHam (prodAddr N (gateAddr g) (windowAddr T t)) (propG T t g)) =
      propTerm N T t g := by
  rw [toMatrix_localPauliHam (prop_support hg ht htT).1 (prop_support hg ht htT).2,
    gaussMatrix_propG]
  · rfl
  · rw [gaussMatrix_propG]
    exact propLocal_isHermitian T t g

/-! ## The Pauli Hamiltonian -/

/-- **Pauli terms of the input Hamiltonian.** -/
def inputPauli (x : List Bool) (m a : ℕ) : PauliHam :=
  (List.finRange x.length).flatMap (fun q =>
      localPauliHam (prodAddr (x.length + m + a) ![q.val] ![0]) (inputG x[q])) ++
    (List.finRange a).flatMap fun j =>
      localPauliHam (prodAddr (x.length + m + a) ![x.length + m + j.val] ![0]) (inputG false)

/-- **Pauli terms of the output Hamiltonian.** -/
def outputPauli (N T : ℕ) : PauliHam :=
  localPauliHam (prodAddr N ![0] ![T - 1]) outputG

/-- **Pauli terms of the clock Hamiltonian.** -/
def clockPauli (N T : ℕ) : PauliHam :=
  (List.finRange (T - 1)).flatMap fun r =>
    localPauliHam (prodAddr N (![] : Fin 0 → ℕ) ![r.val, r.val + 1]) clockG

/-- **Pauli terms of the propagation Hamiltonian.** -/
def propPauli (N : ℕ) (gs : List QGate) : PauliHam :=
  (List.finRange gs.length).flatMap fun i =>
    localPauliHam (prodAddr N (gateAddr gs[i]) (windowAddr gs.length (i.val + 1)))
      (propG gs.length (i.val + 1) gs[i])

/-- **Pauli expansion of the Feynman–Kitaev Hamiltonian.** For an input $x$, a witness register
of $m$ qubits, $a$ ancilla qubits and a gate list, the list of pairs (rational coefficient, Pauli
string on the $|x| + m + a$ system qubits followed by one clock qubit per gate) whose matrix is
the Feynman–Kitaev Hamiltonian. The coefficients are computed by rational arithmetic from the
encoded gate entries. -/
def fkPauliTerms (x : List Bool) (m a : ℕ) (gs : List QGate) : PauliHam :=
  inputPauli x m a ++ outputPauli (x.length + m + a) gs.length ++
    clockPauli (x.length + m + a) gs.length ++ propPauli (x.length + m + a) gs

theorem toMatrix_inputPauli (x : List Bool) (m a : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    toMatrix (x.length + m + a + T) (inputPauli x m a) = inputHamiltonian x m a T := by
  unfold inputPauli inputHamiltonian
  rw [toMatrix_append, toMatrix_flatMap, toMatrix_flatMap, Finset.sum_range, Fin.sum_univ_def,
    Fin.sum_univ_def]
  congr 1
  · congr 1
    refine List.map_congr_left fun q _ => ?_
    exact toMatrix_localPauliHam_input (by omega) hT _
  · congr 1
    refine List.map_congr_left fun j _ => ?_
    exact toMatrix_localPauliHam_input (by omega) hT _

theorem toMatrix_clockPauli (N T : ℕ) :
    toMatrix (N + T) (clockPauli N T) = clockHamiltonian N T := by
  unfold clockPauli clockHamiltonian
  rw [toMatrix_flatMap, Finset.sum_range, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  exact toMatrix_localPauliHam_clock (by omega)

theorem toMatrix_propPauli {N : ℕ} {gs : List QGate} (hgs : ∀ g ∈ gs, g.1 < g.2.1 ∧ g.2.1 < N) :
    toMatrix (N + gs.length) (propPauli N gs) = propHamiltonian N gs := by
  unfold propPauli propHamiltonian
  rw [toMatrix_flatMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  exact toMatrix_localPauliHam_prop (hgs _ (List.getElem_mem i.isLt)) (by omega) i.isLt

/-- **The Pauli expansion is exact.** If every gate acts on two qubits $i < j$ of the
$N = |x| + m + a$ system qubits and there is at least one gate, the matrix of the list of
weighted Pauli strings is the Feynman–Kitaev Hamiltonian.

Source: A. Yu. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4. -/
theorem toMatrix_fkPauliTerms {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, g.1 < g.2.1 ∧ g.2.1 < x.length + m + a) (hT : 1 ≤ gs.length) :
    toMatrix (x.length + m + a + gs.length) (fkPauliTerms x m a gs) = fkHamiltonian x m a gs := by
  have hN : 1 ≤ x.length + m + a := by
    have := (hgs _ (List.getElem_mem (show 0 < gs.length by omega))).2
    omega
  unfold fkPauliTerms fkHamiltonian outputHamiltonian
  rw [toMatrix_append, toMatrix_append, toMatrix_append, toMatrix_inputPauli x m a hT,
    outputPauli, toMatrix_localPauliHam_output hN hT, toMatrix_clockPauli, toMatrix_propPauli hgs]

/-- **The Pauli expansion is exact for well-formed gates.** -/
theorem toMatrix_fkPauliTerms_of_wellFormed {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length) :
    toMatrix (x.length + m + a + gs.length) (fkPauliTerms x m a gs) = fkHamiltonian x m a gs :=
  toMatrix_fkPauliTerms (fun g hg => ⟨(hgs g hg).1, (hgs g hg).2.1⟩) hT

/-! ## Validity and locality -/

/-- **The strings are valid.** Under the hypotheses of exactness, every string lists distinct
qubits below $|x| + m + a + T$. -/
theorem valid_fkPauliTerms {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, g.1 < g.2.1 ∧ g.2.1 < x.length + m + a) (hT : 1 ≤ gs.length) :
    Valid (x.length + m + a + gs.length) (fkPauliTerms x m a gs) := by
  have hN : 1 ≤ x.length + m + a := by
    have := (hgs _ (List.getElem_mem (show 0 < gs.length by omega))).2
    omega
  intro t ht
  simp only [fkPauliTerms, inputPauli, outputPauli, clockPauli, propPauli, List.mem_append,
    List.mem_flatMap] at ht
  rcases ht with (((⟨q, _, hq⟩ | ⟨j, _, hj⟩) | ho) | ⟨r, _, hr⟩) | ⟨i, _, hi⟩
  · exact valid_localPauliHam (inputTerm_support (by omega) hT).1
      (inputTerm_support (by omega) hT).2 _ t hq
  · exact valid_localPauliHam (inputTerm_support (by omega) hT).1
      (inputTerm_support (by omega) hT).2 _ t hj
  · exact valid_localPauliHam (outputTerm_support hN hT).1 (outputTerm_support hN hT).2 _ t ho
  · have hs := clockTerm_support (N := x.length + m + a) (T := gs.length) (r := r.val)
      (by omega)
    exact valid_localPauliHam hs.1 hs.2 _ t hr
  · have hs := prop_support (T := gs.length) (hgs _ (List.getElem_mem i.isLt))
      (show 1 ≤ i.val + 1 by omega) i.isLt
    exact valid_localPauliHam hs.1 hs.2 _ t hi

/-- **The Hamiltonian is $5$-local.** Every string lists at most $5$ qubits. -/
theorem weightLE_fkPauliTerms (x : List Bool) (m a : ℕ) (gs : List QGate) :
    WeightLE 5 (fkPauliTerms x m a gs) := by
  intro t ht
  simp only [fkPauliTerms, inputPauli, outputPauli, clockPauli, propPauli, List.mem_append,
    List.mem_flatMap] at ht
  rcases ht with (((⟨q, _, hq⟩ | ⟨j, _, hj⟩) | ho) | ⟨r, _, hr⟩) | ⟨i, _, hi⟩
  · exact (weightLE_localPauliHam _ _ t hq).trans (by norm_num)
  · exact (weightLE_localPauliHam _ _ t hj).trans (by norm_num)
  · exact (weightLE_localPauliHam _ _ t ho).trans (by norm_num)
  · exact (weightLE_localPauliHam _ _ t hr).trans (by norm_num)
  · exact (weightLE_localPauliHam _ _ t hi).trans
      (by have := clockWindow_length_le gs.length (i.val + 1); omega)

/-! ## Size bounds -/

/-- **Number of strings.** At most $16(|x| + a + T + 1) + 1024\, T$. -/
theorem length_fkPauliTerms_le (x : List Bool) (m a : ℕ) (gs : List QGate) :
    (fkPauliTerms x m a gs).length ≤ 16 * (x.length + a + gs.length + 1) + 1024 * gs.length := by
  have h16 : ∀ {k : ℕ} (addr : Fin k → ℕ) (E : GaussLocal k), k = 2 →
      (localPauliHam addr E).length ≤ 16 := by
    intro k addr E hk
    subst hk
    exact length_localPauliHam_le addr E
  have hin1 := length_flatMap_le (List.finRange x.length) (c := 16) (fun q =>
    localPauliHam (prodAddr (x.length + m + a) ![q.val] ![0]) (inputG x[q]))
    fun _ => h16 _ _ rfl
  have hin2 := length_flatMap_le (List.finRange a) (c := 16) (fun j =>
    localPauliHam (prodAddr (x.length + m + a) ![x.length + m + j.val] ![0]) (inputG false))
    fun _ => h16 _ _ rfl
  have hout : (outputPauli (x.length + m + a) gs.length).length ≤ 16 := h16 _ _ rfl
  have hclock := length_flatMap_le (List.finRange (gs.length - 1)) (c := 16) (fun r =>
    localPauliHam (prodAddr (x.length + m + a) (![] : Fin 0 → ℕ) ![r.val, r.val + 1]) clockG)
    fun _ => h16 _ _ rfl
  have hprop := length_flatMap_le (List.finRange gs.length) (c := 1024) (fun i =>
    localPauliHam (prodAddr (x.length + m + a) (gateAddr gs[i])
      (windowAddr gs.length (i.val + 1))) (propG gs.length (i.val + 1) gs[i])) fun i =>
    (length_localPauliHam_le _ _).trans (by
      have := clockWindow_length_le gs.length (i.val + 1)
      calc 4 ^ (2 + (clockWindow gs.length (i.val + 1)).length) ≤ 4 ^ 5 :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 1024 := by norm_num)
  simp only [List.length_finRange] at hin1 hin2 hclock hprop
  simp only [fkPauliTerms, inputPauli, clockPauli, propPauli, List.length_append]
  omega

theorem entryL1_inputG_le (b : Bool) : entryL1 (inputG b) ≤ 1 := by
  have h := entryL1_kronG_le (outerG ![if b then 0 else 1] ![if b then 0 else 1])
    (outerG (![0] : Fin 1 → ZMod 2) ![0])
  rw [entryL1_outerG, entryL1_outerG, mul_one] at h
  exact h

theorem entryL1_outputG_le : entryL1 outputG ≤ 1 := by
  have h := entryL1_kronG_le (outerG (![0] : Fin 1 → ZMod 2) ![0])
    (outerG (![1] : Fin 1 → ZMod 2) ![1])
  rw [entryL1_outerG, entryL1_outerG, mul_one] at h
  exact h

theorem entryL1_clockG_le : entryL1 clockG ≤ 1 := by
  have h := entryL1_kronG_le (oneG 0) (outerG (![0, 1] : Fin 2 → ZMod 2) ![0, 1])
  rw [entryL1_oneG, entryL1_outerG, pow_zero, mul_one] at h
  exact h

theorem entryL1_transitionG_le {l : ℕ} (U : GaussLocal 2) (p p' : Fin l → ZMod 2) :
    entryL1 (transitionG U p p') ≤ 4 + entryL1 U := by
  have h1 := entryL1_kronG_le (oneG 2) (addG (outerG p p) (outerG p' p'))
  have h2 := entryL1_addG_le (outerG p p) (outerG p' p')
  have h3 := entryL1_kronG_le U (outerG p p')
  have h4 := entryL1_kronG_le (conjTG U) (outerG p' p)
  have h5 := entryL1_subG_le (subG (kronG (oneG 2) (addG (outerG p p) (outerG p' p')))
    (kronG U (outerG p p'))) (kronG (conjTG U) (outerG p' p))
  have h6 := entryL1_subG_le (kronG (oneG 2) (addG (outerG p p) (outerG p' p')))
    (kronG U (outerG p p'))
  rw [entryL1_outerG, entryL1_outerG] at h2
  rw [entryL1_oneG] at h1
  rw [entryL1_outerG, mul_one] at h3
  rw [entryL1_outerG, mul_one, entryL1_conjTG] at h4
  rw [transitionG, entryL1_smulG, abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2)]
  norm_num at h1
  linarith

/-- **Entry norm of a gate.** The sum of the absolute values of the real and imaginary parts of
the $16$ entries of the matrix of a gate. -/
def gateL1 (g : QGate) : ℚ := entryL1 (gateG g)

/-- **Coefficient norm.** The sum of the absolute values of the coefficients is at most
$|x| + a + T + 1 + \sum_t (4 + L_1(g_t))$. -/
theorem normBound_fkPauliTerms_le (x : List Bool) (m a : ℕ) (gs : List QGate) :
    normBound (fkPauliTerms x m a gs) ≤
      x.length + a + gs.length + 1 + ∑ i : Fin gs.length, (4 + gateL1 gs[i]) := by
  have hsum1 : ∀ n : ℕ, ((List.finRange n).map fun _ => (1 : ℚ)).sum = n := fun n => by simp
  have hin1 : normBound ((List.finRange x.length).flatMap fun q =>
      localPauliHam (prodAddr (x.length + m + a) ![q.val] ![0]) (inputG x[q])) ≤ x.length := by
    rw [normBound_flatMap, ← hsum1]
    exact List.sum_le_sum fun q _ =>
      (normBound_localPauliHam_le _ _).trans (entryL1_inputG_le _)
  have hin2 : normBound ((List.finRange a).flatMap fun j =>
      localPauliHam (prodAddr (x.length + m + a) ![x.length + m + j.val] ![0])
        (inputG false)) ≤ a := by
    rw [normBound_flatMap, ← hsum1]
    exact List.sum_le_sum fun q _ =>
      (normBound_localPauliHam_le _ _).trans (entryL1_inputG_le _)
  have hout : normBound (outputPauli (x.length + m + a) gs.length) ≤ 1 :=
    (normBound_localPauliHam_le _ _).trans entryL1_outputG_le
  have hclock : normBound (clockPauli (x.length + m + a) gs.length) ≤ gs.length := by
    unfold clockPauli
    rw [normBound_flatMap]
    calc _ ≤ ((List.finRange (gs.length - 1)).map fun _ => (1 : ℚ)).sum :=
          List.sum_le_sum fun r _ => (normBound_localPauliHam_le _ _).trans entryL1_clockG_le
      _ = ((gs.length - 1 : ℕ) : ℚ) := hsum1 _
      _ ≤ gs.length := by exact_mod_cast Nat.sub_le _ _
  have hprop : normBound (propPauli (x.length + m + a) gs) ≤
      ∑ i : Fin gs.length, (4 + gateL1 gs[i]) := by
    unfold propPauli
    rw [normBound_flatMap, Fin.sum_univ_def]
    exact List.sum_le_sum fun i _ =>
      (normBound_localPauliHam_le _ _).trans (entryL1_transitionG_le _ _ _)
  simp only [fkPauliTerms, inputPauli, normBound_append]
  linarith

/-- **Entries of a unitary matrix are bounded.** If $U^* U = I$, every entry has squared modulus
at most $1$. -/
theorem normSq_le_one_of_star_mul_self_eq_one {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : star U * U = 1) (i j : Fin 2 × Fin 2) : Complex.normSq (U i j) ≤ 1 := by
  have h := congrFun (congrFun hU j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have hre := congrArg Complex.re h
  have hn : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
    simp [Complex.normSq_apply]
  simp only [Complex.re_sum, Matrix.star_apply, hn, Complex.one_re] at hre
  rw [← hre]
  exact Finset.single_le_sum (f := fun i => Complex.normSq (U i j))
    (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

theorem abs_add_abs_gateG_le {N : ℕ} {g : QGate} (hg : QGateWellFormed N g)
    (y z : Fin 2 → ZMod 2) : |(gateG g y z).1| + |(gateG g y z).2| ≤ 2 := by
  have hn := normSq_le_one_of_star_mul_self_eq_one hg.2.2 (bitPairEquiv y) (bitPairEquiv z)
  have hre : ((gateG g y z).1 : ℝ) =
      (matrixOfEntries g.2.2 (bitPairEquiv y) (bitPairEquiv z)).re := rfl
  have him : ((gateG g y z).2 : ℝ) =
      (matrixOfEntries g.2.2 (bitPairEquiv y) (bitPairEquiv z)).im := rfl
  rw [Complex.normSq_apply, ← hre, ← him] at hn
  have h : |((gateG g y z).1 : ℝ)| + |((gateG g y z).2 : ℝ)| ≤ 2 := by
    have h1 : |((gateG g y z).1 : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg ((gateG g y z).2 : ℝ)],
        by nlinarith [sq_nonneg ((gateG g y z).2 : ℝ)]⟩
    have h2 : |((gateG g y z).2 : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg ((gateG g y z).1 : ℝ)],
        by nlinarith [sq_nonneg ((gateG g y z).1 : ℝ)]⟩
    linarith
  exact_mod_cast h

/-- **Entry norm of a unitary gate.** For a well-formed gate, $L_1(g) \le 32$. -/
theorem gateL1_le_of_wellFormed {N : ℕ} {g : QGate} (hg : QGateWellFormed N g) :
    gateL1 g ≤ 32 := by
  calc gateL1 g ≤ ∑ _y : Fin 2 → ZMod 2, ∑ _z : Fin 2 → ZMod 2, (2 : ℚ) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => abs_add_abs_gateG_le hg y z
    _ = 32 := by
        simp only [Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul]
        norm_num

/-- **Coefficient norm for unitary gates.** For gates well-formed on the system qubits, the sum
of the absolute values of the coefficients is at most $|x| + a + 37\, T + 1$. -/
theorem normBound_fkPauliTerms_le_of_wellFormed {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) :
    normBound (fkPauliTerms x m a gs) ≤ x.length + a + 37 * gs.length + 1 := by
  have h := normBound_fkPauliTerms_le x m a gs
  have hs : ∑ i : Fin gs.length, (4 + gateL1 gs[i]) ≤ ∑ _i : Fin gs.length, (36 : ℚ) :=
    Finset.sum_le_sum fun i _ => by
      have : gateL1 gs[i] ≤ 32 := gateL1_le_of_wellFormed (hgs _ (List.getElem_mem i.isLt))
      linarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  linarith

/-! ## Denominators and bit sizes -/

/-- **Denominator of an encoded rational.** $q$ for the encoding $(s, p, q)$ with $q \ne 0$, and
$1$ when $q = 0$ (the encoded value is then $0$). -/
def encDen (e : RatEnc) : ℕ := if e.2.2 = 0 then 1 else e.2.2

theorem encDen_pos (e : RatEnc) : 0 < encDen e := by
  unfold encDen
  split_ifs with h
  · exact Nat.one_pos
  · exact Nat.pos_of_ne_zero h

theorem scaledInt_toRat (e : RatEnc) : ScaledInt (encDen e) (toRat e) := by
  obtain ⟨s, p, q⟩ := e
  by_cases hq : q = 0
  · exact ⟨0, by simp [encDen, toRat, hq]⟩
  · have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    have hd : encDen (s, p, q) = q := ite_eq_right hq
    refine ⟨(if s then -1 else 1) * p, ?_⟩
    rw [hd]
    unfold toRat
    cases s <;> simp <;> field_simp

/-- **Denominator of a gate.** The product of the denominators of the real and imaginary parts
of the $16$ entries of the matrix of a gate. -/
def gateDen (g : QGate) : ℕ :=
  ∏ y : Fin 2 → ZMod 2, ∏ z : Fin 2 → ZMod 2,
    (encDen (gateEntry g y z).1 * encDen (gateEntry g y z).2)

theorem gateDen_pos (g : QGate) : 0 < gateDen g :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ =>
    Nat.mul_pos (encDen_pos _) (encDen_pos _)

theorem entryScaled_gateG (g : QGate) : EntryScaled (gateDen g) (gateG g) := by
  intro y z
  have hdvd : encDen (gateEntry g y z).1 * encDen (gateEntry g y z).2 ∣ gateDen g :=
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ z)).trans
      (Finset.dvd_prod_of_mem (fun y => ∏ z : Fin 2 → ZMod 2,
        (encDen (gateEntry g y z).1 * encDen (gateEntry g y z).2)) (Finset.mem_univ y))
  exact ⟨(scaledInt_toRat _).of_dvd ((Dvd.intro _ rfl).trans hdvd),
    (scaledInt_toRat _).of_dvd ((Dvd.intro_left _ rfl).trans hdvd)⟩

theorem entryScaled_transitionG {l D : ℕ} {U : GaussLocal 2} (hU : EntryScaled D U)
    (p p' : Fin l → ZMod 2) : EntryScaled (2 * D) (transitionG U p p') :=
  ((((entryScaled_oneG D 2).kronG ((entryScaled_outerG 1 p p).addG
      (entryScaled_outerG 1 p' p'))).subG (hU.kronG (entryScaled_outerG 1 p p'))).subG
    (hU.conjTG.kronG (entryScaled_outerG 1 p' p))).half

/-- **Denominator of a gate list.** The product of the denominators of its gates. -/
def fkDen (gs : List QGate) : ℕ := (gs.map gateDen).prod

theorem fkDen_pos (gs : List QGate) : 0 < fkDen gs :=
  List.prod_pos fun d hd => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hd
    exact gateDen_pos g

/-- **Denominators of the coefficients.** Every coefficient becomes an integer when multiplied by
$64 D$, where $D$ is the product of the denominators of the encoded gate entries. -/
theorem scaledInt_coeff_fkPauliTerms (x : List Bool) (m a : ℕ) (gs : List QGate)
    {t : ℚ × PauliString} (ht : t ∈ fkPauliTerms x m a gs) :
    ScaledInt (64 * fkDen gs) t.1 := by
  have h4 : 2 ^ 2 * 1 ∣ 64 * fkDen gs := Dvd.dvd.mul_right (by norm_num) _
  simp only [fkPauliTerms, inputPauli, outputPauli, clockPauli, propPauli, List.mem_append,
    List.mem_flatMap] at ht
  rcases ht with (((⟨q, _, hq⟩ | ⟨j, _, hj⟩) | ho) | ⟨r, _, hr⟩) | ⟨i, _, hi⟩
  · exact (scaledInt_of_mem_localPauliHam ((entryScaled_outerG 1 _ _).kronG
      (entryScaled_outerG 1 _ _)) hq).of_dvd h4
  · exact (scaledInt_of_mem_localPauliHam ((entryScaled_outerG 1 _ _).kronG
      (entryScaled_outerG 1 _ _)) hj).of_dvd h4
  · exact (scaledInt_of_mem_localPauliHam ((entryScaled_outerG 1 _ _).kronG
      (entryScaled_outerG 1 _ _)) ho).of_dvd h4
  · exact (scaledInt_of_mem_localPauliHam ((entryScaled_oneG 1 0).kronG
      (entryScaled_outerG 1 _ _)) hr).of_dvd h4
  · have hw := clockWindow_length_le gs.length (i.val + 1)
    refine (scaledInt_of_mem_localPauliHam
      (entryScaled_transitionG (entryScaled_gateG gs[i]) _ _) hi).of_dvd ?_
    rw [← mul_assoc]
    refine mul_dvd_mul ?_ (List.dvd_prod (List.mem_map_of_mem (List.getElem_mem i.isLt)))
    rw [← pow_succ, show (64 : ℕ) = 2 ^ 6 by norm_num]
    exact pow_dvd_pow 2 (by omega)

/-- **Bit size of the coefficients.** Every coefficient is $z / (64 D)$ for an integer $z$ with
$|z| \le 64 D B$, where $D$ is the product of the denominators of the encoded gate entries and
$B = |x| + a + T + 1 + \sum_t (4 + L_1(g_t))$. -/
theorem exists_int_coeff_fkPauliTerms (x : List Bool) (m a : ℕ) (gs : List QGate)
    {t : ℚ × PauliString} (ht : t ∈ fkPauliTerms x m a gs) :
    ∃ z : ℤ, t.1 = z / (64 * fkDen gs : ℚ) ∧
      |(z : ℚ)| ≤ 64 * fkDen gs *
        (x.length + a + gs.length + 1 + ∑ i : Fin gs.length, (4 + gateL1 gs[i])) := by
  obtain ⟨z, hz⟩ := scaledInt_coeff_fkPauliTerms x m a gs ht
  have hD : (0 : ℚ) < 64 * fkDen gs := by
    have := fkDen_pos gs
    positivity
  push_cast at hz
  refine ⟨z, by rw [← hz, mul_div_cancel_right₀ _ hD.ne'], ?_⟩
  rw [← hz, abs_mul, abs_of_pos hD, mul_comm]
  exact mul_le_mul_of_nonneg_left ((abs_le_normBound ht).trans
    (normBound_fkPauliTerms_le x m a gs)) hD.le

end Cslib.Complexity.Classes.QMA.FeynmanKitaev.PauliForm
