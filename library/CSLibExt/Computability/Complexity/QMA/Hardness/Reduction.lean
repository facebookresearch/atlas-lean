/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Hardness.Assembly
public import CSLibExt.Computability.Complexity.QMA.LocalityReduction.Bounds

/-!
# The QMA-hardness map to the 2-local Hamiltonian problem

This file instantiates the hardness map of `Hardness.Assembly` with the locality reduction of
`LocalityReduction.Pipeline`, which takes the Feynman–Kitaev Pauli expansion as it is: both work on
the Pauli Hamiltonians of `LocalityReduction.PauliHam`.

* `isLocalityReducer_localityReducer`: the locality reduction is a locality reducer.
* `hardRed_mem_localHamYes`, `hardRed_mem_localHamNo`: for verifier data deciding a promise
  problem with completeness $2/3$ and soundness $1/3$, the hardness map sends yes-instances to
  yes-instances and no-instances to no-instances of the 2-local Hamiltonian problem.
* `padCount_le_eval_padCountPoly`, `exists_padCount_le`: the number of zero terms appended to
  the output is bounded by a polynomial in $|x|$ with natural-number coefficients, explicit in
  polynomial bounds on the gate and ancilla counts of the amplified verifier.
* `HardRedPolyTime` states that the hardness map is polynomial-time for all such verifier data
  (proved in `Hardness.PolyTimeGlue`); `promiseReduces_localHam_of_hardRedPolyTime` derives from
  it a polynomial-time reduction from every QMA promise problem to the 2-local Hamiltonian
  problem.

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; J. Kempe, A. Y. Kitaev and O. Regev, The complexity of
the local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097
(arXiv:quant-ph/0406180), Sections 2, 5 and 6.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.Hardness

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open MetaMathlibExt.ComplexityTheory

/-! ## The locality reducer -/

/-- **The locality reducer.** The reduction of Pauli Hamiltonians of locality at most $5$ to
2-local Hamiltonians, by subdivision and three-body perturbation gadgets. -/
def localityReducer (n : ℕ) (ε : ℚ) (H : LocalityReduction.PauliHam) :
    ℕ × List LocalTerm × ℚ × ℚ :=
  LocalityReduction.reduce n ε H

/-- **The locality reduction is a locality reducer.** -/
theorem isLocalityReducer_localityReducer : IsLocalityReducer localityReducer := by
  intro n ε H hV hw hε
  obtain ⟨hval, hσ, hH, hE⟩ := LocalityReduction.reduce_spec hV hw hε
  have h2 : 2 ≤ (LocalityReduction.reduce n ε H).1 := by
    have h := (LocalityReduction.reduceStages_spec hV hw
      (LocalityReduction.reduceAcc_pos hε)).2.2.1
    change 2 ≤ (LocalityReduction.reduceStage3 n (LocalityReduction.reduceAcc ε) H).1
    omega
  exact ⟨h2, hval, hσ, hH, fun _ => hE⟩

/-! ## The number of zero terms -/

/-- **Bound on the size parameter of the locality reduction.** For polynomials $G$ and $A$, the
polynomial $16 (X + A + G + 1) + 1024 G + (X + A + 37 G + 1) + 256 (G + 1)^3 + 1$. -/
noncomputable def scaleArgPoly (G A : Polynomial ℕ) : Polynomial ℕ :=
  16 * (Polynomial.X + A + G + 1) + 1024 * G + (Polynomial.X + A + 37 * G + 1) +
    256 * (G + 1) ^ 3 + 1

/-- **Bound on the number of zero terms.** For polynomials $G$ and $A$, and
$Y = 16 (X + A + G + 1) + 1024 G + (X + A + 37 G + 1) + 256 (G + 1)^3 + 1$, the polynomial
$32 \bigl(8 \cdot 2^{128} (2^{32} (2^{32} Y^{11})^{11})^{52} + 1\bigr) (G + 1)^3$. -/
noncomputable def padCountPoly (G A : Polynomial ℕ) : Polynomial ℕ :=
  32 * (8 * (2 ^ 128 * (2 ^ 32 * (2 ^ 32 * scaleArgPoly G A ^ 11) ^ 11) ^ 52) + 1) * (G + 1) ^ 3

-- The scale bound of the locality reduction is monotone on the nonnegative rationals.
private theorem scaleBound_mono {y z : ℚ} (hy : 0 ≤ y) (h : y ≤ z) :
    8 * (2 ^ 128 * (2 ^ 32 * (2 ^ 32 * y ^ 11) ^ 11) ^ 52) + 1 ≤
      8 * (2 ^ 128 * (2 ^ 32 * (2 ^ 32 * z ^ 11) ^ 11) ^ 52) + 1 := by
  have h1 : y ^ 11 ≤ z ^ 11 := pow_le_pow_left₀ hy h 11
  have h2 : (2 : ℚ) ^ 32 * y ^ 11 ≤ 2 ^ 32 * z ^ 11 := mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h2' : (0 : ℚ) ≤ 2 ^ 32 * y ^ 11 := mul_nonneg (by norm_num) (pow_nonneg hy 11)
  have h3 := pow_le_pow_left₀ h2' h2 11
  have h4 : (2 : ℚ) ^ 32 * (2 ^ 32 * y ^ 11) ^ 11 ≤ 2 ^ 32 * (2 ^ 32 * z ^ 11) ^ 11 :=
    mul_le_mul_of_nonneg_left h3 (by norm_num)
  have h4' : (0 : ℚ) ≤ 2 ^ 32 * (2 ^ 32 * y ^ 11) ^ 11 :=
    mul_nonneg (by norm_num) (pow_nonneg h2' 11)
  have h5 := pow_le_pow_left₀ h4' h4 52
  have h6 : (2 : ℚ) ^ 128 * (2 ^ 32 * (2 ^ 32 * y ^ 11) ^ 11) ^ 52 ≤
      2 ^ 128 * (2 ^ 32 * (2 ^ 32 * z ^ 11) ^ 11) ^ 52 :=
    mul_le_mul_of_nonneg_left h5 (by norm_num)
  have h7 : (8 : ℚ) * (2 ^ 128 * (2 ^ 32 * (2 ^ 32 * y ^ 11) ^ 11) ^ 52) ≤
      8 * (2 ^ 128 * (2 ^ 32 * (2 ^ 32 * z ^ 11) ^ 11) ^ 52) :=
    mul_le_mul_of_nonneg_left h6 (by norm_num)
  exact add_le_add h7 le_rfl

-- The scale of the locality reduction is at most the scale bound at any upper bound on its size
-- parameter.
private theorem reduce_scale_le {n : ℕ} {H : LocalityReduction.PauliHam} {ε Y : ℚ} (hε : 0 < ε)
    (hY : (H.length : ℚ) + LocalityReduction.normBound H +
      1 / LocalityReduction.reduceAcc ε + 1 ≤ Y) :
    (LocalityReduction.reduce n ε H).2.2.1 ≤
      8 * (2 ^ 128 * (2 ^ 32 * (2 ^ 32 * Y ^ 11) ^ 11) ^ 52) + 1 := by
  have h0 : (0 : ℚ) ≤ (H.length : ℚ) + LocalityReduction.normBound H +
      1 / LocalityReduction.reduceAcc ε + 1 :=
    add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _)
      (LocalityReduction.normBound_nonneg H))
      (one_div_nonneg.mpr (LocalityReduction.reduceAcc_pos hε).le)) zero_le_one
  have h := (LocalityReduction.reduce_scale_bound n H hε rfl).1
  simp only [LocalityReduction.tbC, LocalityReduction.subC] at h
  exact h.trans (scaleBound_mono h0 hY)

/-- **The number of zero terms is polynomially bounded.** Let verifier data decide a promise
problem, and let $G$ and $A$ be polynomials with natural-number coefficients bounding the number
of gates and the ancilla count of the amplified verifier. Then for every input $x$ the number
$\lceil 1/(b' - a') \rceil$ of zero terms appended by the hardness map is at most
$32 \bigl(8 \cdot 2^{128} (2^{32} (2^{32} Y^{11})^{11})^{52} + 1\bigr) (G + 1)^3$ evaluated at
$|x|$, where $Y = 16 (X + A + G + 1) + 1024 G + (X + A + 37 G + 1) + 256 (G + 1)^3 + 1$.

The proof combines the promise gap $B - A \ge 1/(16 (T + 1)^3)$, the bounds on the number and
the coefficient norm of the Feynman–Kitaev Pauli strings, and the bound on the scale of the
locality reduction. -/
theorem padCount_le_eval_padCountPoly {V : VerifierData} {Yes No : Set (List Bool)}
    (hV : V.Decides Yes No) {G A : Polynomial ℕ}
    (hG : ∀ x, (V.ampGates x).length ≤ G.eval x.length) (hA : ∀ n, V.ampAnc n ≤ A.eval n)
    (x : List Bool) :
    padCount (noBound localityReducer V x - yesBound localityReducer V x) ≤
      (padCountPoly G A).eval x.length := by
  obtain ⟨hwf, hP, -, -, -, -⟩ := VerifierData.amplified_spec hV
  obtain ⟨hValid, hW, -, -, -, -⟩ := VerifierData.fk_spec hV
  have hε := V.accuracy_pos hV x
  set r := x.length with hr
  set T := (V.ampGates x).length with hT
  set Bt := V.highThreshold x
  set At := V.lowThreshold x
  set ε := V.accuracy x with hεdef
  set σ := (reducedInstance localityReducer V x).2.2.1 with hσdef
  set τ := (reducedInstance localityReducer V x).2.2.2
  set u : ℚ := ((T : ℚ) + 1) ^ 3 with hu
  have hεeq : ε = (Bt - At) / 4 := rfl
  have hu1 : 1 ≤ u := one_le_pow₀ (by linarith [(Nat.cast_nonneg T : (0 : ℚ) ≤ T)])
  -- the promise gap
  have hgap : 1 / (16 * u) ≤ Bt - At := gapLow_add_le_gapHigh (hP x)
  have hBA : 1 ≤ 16 * u * (Bt - At) := by
    have := (div_le_iff₀ (by linarith only [hu1] : (0 : ℚ) < 16 * u)).mp hgap
    linarith
  have hBApos : 0 < Bt - At := lt_of_lt_of_le (one_div_pos.mpr (by linarith only [hu1])) hgap
  have hσpos : 0 < σ := (isLocalityReducer_localityReducer _ _ _ (hValid x) (hW x) hε).2.2.1
  -- the accuracy of the stages
  have hε' : 1 / (64 * u) ≤ ε := by
    calc 1 / (64 * u) = (1 / (16 * u)) / 4 := by
          rw [div_div, mul_comm (16 * u) 4, ← mul_assoc]
          norm_num
      _ ≤ (Bt - At) / 4 := by gcongr
      _ = ε := hεeq.symm
  have hm : 1 / (64 * u) ≤ min ε 1 :=
    le_min hε' (by rw [div_le_one (by linarith only [hu1])]; linarith only [hu1])
  have hmpos : 0 < min ε 1 := lt_of_lt_of_le (one_div_pos.mpr (by linarith only [hu1])) hm
  have hinv : 1 / LocalityReduction.reduceAcc ε ≤ 256 * u := by
    unfold LocalityReduction.reduceAcc
    rw [one_div_div, div_le_iff₀ hmpos]
    have := (div_le_iff₀ (by linarith only [hu1] : (0 : ℚ) < 64 * u)).mp hm
    nlinarith
  -- the size parameter
  obtain ⟨g, hg⟩ : ∃ g : ℕ, G.eval r = g := ⟨_, rfl⟩
  obtain ⟨aA, haA⟩ : ∃ a : ℕ, A.eval r = a := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, (scaleArgPoly G A).eval r = Y := ⟨_, rfl⟩
  have hTG : (T : ℚ) ≤ g := by
    rw [← hg]
    exact_mod_cast hG x
  have haA' : (V.ampAnc r : ℚ) ≤ aA := by
    rw [← haA]
    exact_mod_cast hA r
  have hlen : ((V.fkHam x).length : ℚ) ≤ 16 * ((r : ℚ) + aA + g + 1) + 1024 * g := by
    have h := FeynmanKitaev.PauliForm.length_fkPauliTerms_le x (V.ampWit r) (V.ampAnc r)
      (V.ampGates x)
    have h' : ((V.fkHam x).length : ℚ) ≤
        16 * ((r : ℚ) + V.ampAnc r + T + 1) + 1024 * T := by
      exact_mod_cast h
    linarith
  have hnorm : LocalityReduction.normBound (V.fkHam x) ≤
      (r : ℚ) + aA + 37 * g + 1 := by
    have h := FeynmanKitaev.PauliForm.normBound_fkPauliTerms_le_of_wellFormed (hwf x)
    have h' : LocalityReduction.normBound (V.fkHam x) ≤
        (r : ℚ) + V.ampAnc r + 37 * T + 1 := h
    linarith
  have huG : u ≤ ((g : ℚ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hYe : (Y : ℚ) = 16 * ((r : ℚ) + aA + g + 1) + 1024 * g + ((r : ℚ) + aA + 37 * g + 1) +
      256 * ((g : ℚ) + 1) ^ 3 + 1 := by
    rw [← hY]
    simp [scaleArgPoly, hg, haA]
  have hXle : ((V.fkHam x).length : ℚ) +
      LocalityReduction.normBound (V.fkHam x) +
        1 / LocalityReduction.reduceAcc ε + 1 ≤ (Y : ℚ) := by
    rw [hYe]
    have : 256 * u ≤ 256 * ((g : ℚ) + 1) ^ 3 := by linarith
    linarith
  have hσS : σ ≤ 8 * (2 ^ 128 * (2 ^ 32 * (2 ^ 32 * (Y : ℚ) ^ 11) ^ 11) ^ 52) + 1 :=
    reduce_scale_le (n := V.fkQubits x) hε hXle
  have hQe : (((padCountPoly G A).eval r : ℕ) : ℚ) =
      32 * (8 * (2 ^ 128 * (2 ^ 32 * (2 ^ 32 * (Y : ℚ) ^ 11) ^ 11) ^ 52) + 1) *
        ((g : ℚ) + 1) ^ 3 := by
    norm_num [padCountPoly, hY, hg]
  have hQ : 32 * u * σ ≤
      32 * (8 * (2 ^ 128 * (2 ^ 32 * (2 ^ 32 * (Y : ℚ) ^ 11) ^ 11) ^ 52) + 1) *
        ((g : ℚ) + 1) ^ 3 := by
    have h1 : 32 * u ≤ 32 * ((g : ℚ) + 1) ^ 3 := by linarith only [huG]
    calc 32 * u * σ ≤ 32 * ((g : ℚ) + 1) ^ 3 *
          (8 * (2 ^ 128 * (2 ^ 32 * (2 ^ 32 * (Y : ℚ) ^ 11) ^ 11) ^ 52) + 1) :=
          mul_le_mul h1 hσS hσpos.le (by positivity)
      _ = _ := mul_right_comm _ _ _
  -- the output gap
  have hgo : noBound localityReducer V x - yesBound localityReducer V x = (Bt - At) / 2 / σ := by
    change (Bt + τ - ε) / σ - (At + τ + ε) / σ = (Bt - At) / 2 / σ
    rw [← sub_div, hεeq]
    congr 1
    ring
  unfold padCount
  rw [hgo, Nat.ceil_le, inv_div, div_le_iff₀ (by linarith only [hBApos]), hQe]
  calc σ ≤ σ * (16 * u * (Bt - At)) := le_mul_of_one_le_right hσpos.le hBA
    _ = (32 * u * σ) * ((Bt - At) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hQ (by linarith only [hBApos])

/-- **The number of zero terms is polynomially bounded.** For verifier data deciding a promise
problem, some polynomial $Q$ with natural-number coefficients bounds the number of zero terms
appended by the hardness map to the image of every input $x$ by $Q(|x|)$. -/
theorem exists_padCount_le {V : VerifierData} {Yes No : Set (List Bool)}
    (hV : V.Decides Yes No) : ∃ Q : Polynomial ℕ, ∀ x : List Bool,
      padCount (noBound localityReducer V x - yesBound localityReducer V x) ≤ Q.eval x.length := by
  obtain ⟨-, -, -, -, -, _, A, G, -, hA, hG⟩ := VerifierData.amplified_spec hV
  exact ⟨padCountPoly G A, padCount_le_eval_padCountPoly hV hG hA⟩

/-! ## The hardness map -/

/-- **The hardness map.** For verifier data, the map sending an input $x$ to the bitstring
encoding of the 2-local Hamiltonian instance built from the Feynman–Kitaev Hamiltonian of the
amplified verifier by the locality reduction. -/
noncomputable def hardRed (V : VerifierData) : List Bool → List Bool :=
  hardRedWith localityReducer V

/-- **Yes-instances map to yes-instances.** For verifier data deciding a promise problem, the
hardness map sends every yes-instance to a yes-instance of the 2-local Hamiltonian problem. -/
theorem hardRed_mem_localHamYes {V : VerifierData} {Yes No : Set (List Bool)}
    (hV : V.Decides Yes No) {x : List Bool} (hx : x ∈ Yes) : hardRed V x ∈ LocalHamYes :=
  hardRedWith_mem_localHamYes isLocalityReducer_localityReducer hV hx

/-- **No-instances map to no-instances.** For verifier data deciding a promise problem, the
hardness map sends every no-instance to a no-instance of the 2-local Hamiltonian problem. -/
theorem hardRed_mem_localHamNo {V : VerifierData} {Yes No : Set (List Bool)}
    (hV : V.Decides Yes No) {x : List Bool} (hx : x ∈ No) : hardRed V x ∈ LocalHamNo :=
  hardRedWith_mem_localHamNo isLocalityReducer_localityReducer hV hx

/-- **Polynomial running time of the hardness map.** For all verifier data deciding some promise
problem, the hardness map is polynomial-time computable. -/
def HardRedPolyTime : Prop :=
  ∀ (V : VerifierData) (Yes No : Set (List Bool)), V.Decides Yes No → IsPolyTime (hardRed V)

/-- **QMA-hardness of the 2-local Hamiltonian problem, given polynomial running time.** If the
hardness map is polynomial-time for all verifier data, every QMA promise problem reduces in
polynomial time to the 2-local Hamiltonian problem. -/
theorem promiseReduces_localHam_of_hardRedPolyTime (hpt : HardRedPolyTime)
    {Yes No : Set (List Bool)} (h : QMAPromise Yes No) :
    PromiseReduces Yes No LocalHamYes LocalHamNo := by
  obtain ⟨V, hV⟩ := qmaPromise_iff_exists_decides.mp h
  exact promiseReduces_of_isPolyTime_hardRedWith isLocalityReducer_localityReducer hV
    (hpt V Yes No hV)

end Cslib.Complexity.Classes.QMA.Hardness
