/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.GameTheory.PrisonersDilemmaStageGame
import QuantumInfo.States.Pure.Qubit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The Eisert–Wilkens–Lewenstein quantum prisoner's dilemma

## i. Overview

Encode cooperation and defection as the two computational basis states. The referee prepares
$J|00\rangle$, the players apply their separate qubit unitaries, and the referee applies $J^*$,
measures both qubits, and awards the classical rewards, temptations, punishments and sucker's
payoffs $(3,5,1,0)$. For the sign in the fourth arXiv version of the paper,
$J(\gamma)=\exp(-i\gamma D\otimes D/2)$, with $D=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$.
The opposite exponential sign is obtained by evaluating the same formula at $-\gamma$.

The four Born probabilities follow from the actual matrix exponential. At zero strategy phases
they factor into classical independent coin probabilities for every entanglement angle. At
$\gamma=\pi/2$ mutual play of $Q=U(0,\pi/2)$ is a Nash equilibrium for the specified two-angle
strategy space. This does not assert equilibrium over unrestricted single-qubit unitaries.

## ii. Key results

* `QuantumDilemma.gate_formulas` evaluates the matrix exponential and proves unitarity.
* `QuantumDilemma.outcome_law` gives all four normalized circuit probabilities.
* `QuantumDilemma.classical_recovery` recovers the classical mixed moves and the payoff table.
* `QuantumDilemma.deviation_payoffs` and `QuantumDilemma.mutual_quantum_nash` give the
  expected payoff against $Q$ and the pure Nash equilibrium within the angle rectangle.

## iii. Table of contents

* A. Strategy gates and the matrix exponential
* B. Circuit probabilities and the classical sector
* C. Unilateral deviations and the restricted Nash equilibrium

## iv. References

J. Eisert, M. Wilkens and M. Lewenstein, *Quantum Games and Quantum Strategies*, Phys. Rev.
Lett. 83 (1999), 3077, [DOI](https://doi.org/10.1103/PhysRevLett.83.3077), read in
[arXiv:quant-ph/9806088v4](https://arxiv.org/pdf/quant-ph/9806088v4): payoffs, Table I, p. 1;
circuit, strategies, exponential and quantum move, (1)–(8), p. 2; Nash deviation payoff, p. 3.
-/

@[expose] public section

noncomputable section

open Matrix Real Complex Finset
open scoped Matrix Kronecker
open MathlibExt.GameTheory

namespace QuantumDilemma

/-! ## A. Strategy gates and the matrix exponential -/

/-- Computational outcomes of a single qubit. -/
private abbrev B :=
  Fin 2

/-- Joint computational outcomes in player order. -/
private abbrev K :=
  B × B

/-- Square complex matrices on a finite register. -/
private abbrev M (d : Type*) :=
  Matrix d d ℂ

/-- The signed bit flip corresponding to classical defection. -/
private def defect : M B :=
  !![0, 1; -1, 0]

/-- Two-qubit generator given by tensoring the defect matrix with itself. -/
private def E :=
  defect ⊗ₖ defect

/-- Computational ordering $00,01,10,11$. -/
private def ix (x : K) : Fin 4 :=
  if x.1 = 0 then (if x.2 = 0 then 0 else 1) else (if x.2 = 0 then 2 else 3)

/-- Unnormalized eigenbasis of the two-qubit generator. -/
private def T : M K :=
  .of fun x y ↦ !![1, 0, 0, 1; 0, 1, 1, 0; 0, -1, 1, 0; 1, 0, 0, -1] (ix x) (ix y)

/-- The same change of basis as an invertible matrix. -/
private def V : (M K)ˣ where
  val := T
  inv := (1 / 2 : ℂ) • Tᵀ
  val_inv := by
    ext ⟨a, b⟩ ⟨c, e⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
      norm_num [T, ix, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Function.swap]
  inv_val := by
    ext ⟨a, b⟩ ⟨c, e⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
      norm_num [T, ix, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Function.swap]

/-- Two equal diagonal entries of each of the two spectral values. -/
private def eig (a b : ℂ) (x : K) :=
  if x.1 = 0 then a else b

private lemma spect (z w : ℂ) :
    (V : M K) * Matrix.diagonal (eig z w) * (↑V⁻¹ : M K) =
      ((z + w) / 2) • 1 + ((z - w) / 2) • E :=
  by
  ext ⟨a, b⟩ ⟨c, e⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
      norm_num [V, T, ix, E, defect, eig, Matrix.mul_apply, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply,
        Function.swap] <;>
    ring

/-- Positive-sign trigonometric form, with a signed angle. -/
private def gate (g : ℝ) : M K :=
  (Real.cos (g / 2) : ℂ) • 1 + (I * (Real.sin (g / 2) : ℂ)) • E

private lemma euler (t : ℝ) :
    Complex.exp ((t : ℂ) * I) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma gateExp (g : ℝ) : NormedSpace.exp ((((g / 2 : ℝ) : ℂ) * I) • E) = gate g := by
  let z := ((g / 2 : ℝ) : ℂ) * I
  have e : (V : M K) * Matrix.diagonal (eig z (-z)) * (↑V⁻¹ : M K) = z • E := by
    rw [spect]; simp
  change NormedSpace.exp (z • E) = _
  rw [← e, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have he : NormedSpace.exp (eig z (-z)) = eig (Complex.exp z) (Complex.exp (-z)) := by
    funext x
    have h :=
      NormedSpace.map_exp (Pi.evalRingHom (fun _ : K ↦ ℂ) x) (continuous_apply x)
        (eig z (-z))
    simp only [Pi.evalRingHom_apply, ← Complex.exp_eq_exp_ℂ] at h; rw [h]; unfold eig
    split <;> rfl
  rw [he, spect]; unfold gate
  have zp := euler (g / 2)
  have zm : Complex.exp (-z) = (Real.cos (g / 2) : ℂ) - (Real.sin (g / 2) : ℂ) * I := by
    change Complex.exp (-(↑(g / 2 : ℝ) * I)) = _
    rw [← neg_mul, ← Complex.ofReal_neg, euler, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  change Complex.exp z = _ at zp; rw [zp, zm]
  congr 1 <;> apply congrArg (fun a : ℂ ↦ a • _) <;> ring

/-- Upper-left entry of a strategy matrix in Cartesian coordinates. -/
private def z (θ φ : ℝ) : ℂ :=
  ⟨Real.cos φ * Real.cos (θ / 2), Real.sin φ * Real.cos (θ / 2)⟩

/-- Single-qubit strategy matrix with a conjugate diagonal. -/
private def localM (p : ℂ) (s : ℝ) : M B :=
  !![p, (s : ℂ); -(s : ℂ), star p]

/-- Cartesian form of the two-angle strategy. -/
private def move (θ φ : ℝ) :=
  localM (z θ φ) (Real.sin (θ / 2))

/-- Entangling gate with symbolic half-angle cosine and sine. -/
private def Jraw (c v : ℝ) : M K :=
  (c : ℂ) • 1 + (I * (v : ℂ)) • E

/-- Final amplitudes for the positive-sign convention. -/
private def state (g a u b v : ℝ) :=
  (gate g)ᴴ *ᵥ ((move a u ⊗ₖ move b v) *ᵥ (gate g *ᵥ Pi.single (0, 0) 1))

/-- Born mass at the indicated computational outcome. -/
private def mass (g a u b v : ℝ) (x : K) :=
  Complex.normSq (state g a u b v x)

/-- Four output amplitudes as functions of the input gate entries. -/
private def amps (cg sg : ℝ) (p q : ℂ) (s t : ℝ) : Matrix B B ℂ :=
  !![⟨(p * q).re, cg * (p * q).im⟩, ⟨-t * p.re + sg * s * q.im, -cg * t * p.im⟩;
    ⟨-s * q.re + sg * t * p.im, -cg * s * q.im⟩, ⟨s * t + sg * (p * q).im, 0⟩]

private lemma rawAmps (c v : ℝ) (p q : ℂ) (s t : ℝ) (h : c ^ 2 + v ^ 2 = 1) (x : K) :
    ((Jraw c v)ᴴ *ᵥ ((localM p s ⊗ₖ localM q t) *ᵥ (Jraw c v *ᵥ Pi.single (0, 0) 1))) x =
      amps (c ^ 2 - v ^ 2) (2 * v * c) p q s t x.1 x.2 :=
  by
  obtain ⟨a, b⟩ := x
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      norm_num [amps, Jraw, localM, E, defect, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, Matrix.one_apply, Pi.single_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Complex.star_def, Complex.mul_re,
        Complex.mul_im] <;>
    first
    | ring1
    | linear_combination (p.re * q.re - p.im * q.im) * h
    | linear_combination (-t * p.re) * h
    | linear_combination (-s * q.re) * h
    | linear_combination (s * t) * h

private lemma amplitudes (g a u b v : ℝ) (x : K) :
    state g a u b v x =
      amps (Real.cos g) (Real.sin g) (z a u) (z b v) (Real.sin (a / 2))
        (Real.sin (b / 2)) x.1 x.2 := by
  have h :=
    rawAmps (Real.cos (g / 2)) (Real.sin (g / 2)) (z a u) (z b v) (Real.sin (a / 2))
      (Real.sin (b / 2)) (Real.cos_sq_add_sin_sq _) x
  have hc : Real.cos (g / 2) ^ 2 - Real.sin (g / 2) ^ 2 = Real.cos g := by
    calc
      _ = Real.cos (g / 2 + g / 2) := by rw [Real.cos_add]; ring
      _ = _ := by congr 1; ring
  have hs : 2 * Real.sin (g / 2) * Real.cos (g / 2) = Real.sin g := by
    rw [← Real.sin_two_mul]; congr 1; ring
  rw [hc, hs] at h; exact h

private lemma phase_eq (θ φ : ℝ) :
    z θ φ = Complex.exp ((φ : ℂ) * I) * (Real.cos (θ / 2) : ℂ) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;>
    simp [z, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re, Complex.mul_im]

private lemma unitU (a u : ℝ) :
    (move a u)ᴴ * move a u = 1 ∧ move a u * (move a u)ᴴ = 1 := by
  have eq : (z a u).re ^ 2 + (z a u).im ^ 2 + (Real.sin (a / 2)) ^ 2 = 1 := by
    unfold z
    dsimp
    linear_combination
      (Real.cos (a / 2)) ^ 2 * Real.cos_sq_add_sin_sq u + Real.cos_sq_add_sin_sq (a / 2)
  generalize hz : z a u = p at eq; generalize hs : Real.sin (a / 2) = t at eq
  unfold move; rw [hz, hs]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [localM, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Complex.star_def, Complex.mul_re, Complex.mul_im, Fin.sum_univ_two] <;>
    nlinarith only [eq]

private lemma unitJ (g : ℝ) : (gate g)ᴴ * gate g = 1 ∧ gate g * (gate g)ᴴ = 1 := by
  have eq := Real.cos_sq_add_sin_sq (g / 2); generalize hc : Real.cos (g / 2) = c at eq
  generalize hs : Real.sin (g / 2) = s at eq
  unfold gate; rw [hc, hs]
  constructor <;> ext ⟨a, b⟩ ⟨u, v⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases u <;>
          fin_cases v <;>
        apply Complex.ext <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, E, defect,
        Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.star_def,
        Complex.mul_re, Complex.mul_im] <;>
    nlinarith only [eq]

/-- Entangler bundled with its unitarity proof. -/
private def jU (g : ℝ) : Matrix.unitaryGroup K ℂ :=
  ⟨gate g, unitJ g⟩

/-- Local strategy bundled with its unitarity proof. -/
private def uU (a u : ℝ) : Matrix.unitaryGroup B ℂ :=
  ⟨move a u, unitU a u⟩

private lemma normalized (g a u b v : ℝ) : ∑ x, mass g a u b v x = 1 := by
  let W := (jU g)⁻¹ * ((uU a u) ⊗ᵤ (uU b v)) * (jU g)
  have he (x : K) : state g a u b v x = W.val x (0, 0) := by
    unfold state
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single]
    rw [MulOpposite.op_one, one_smul]; rfl
  simpa only [mass, he, Complex.normSq_eq_norm_sq] using
    Matrix.unitaryGroup_row_norm W (0, 0)

/-- Payoff to the first player for signed entangling angle. -/
private def alice (g a u b v : ℝ) :=
  3 * mass g a u b v (0, 0) + 5 * mass g a u b v (1, 0) + mass g a u b v (1, 1)

/-- Payoff to the second player for signed entangling angle. -/
private def bob (g a u b v : ℝ) :=
  3 * mass g a u b v (0, 0) + 5 * mass g a u b v (0, 1) + mass g a u b v (1, 1)

/-- Classical probability of the indicated outcome in a zero-phase move. -/
private def coin (θ : ℝ) (i : B) :=
  if i = 0 then Real.cos (θ / 2) ^ 2 else Real.sin (θ / 2) ^ 2

private lemma classicalRows (g a b : ℝ) (x : K) :
    mass g a 0 b 0 x = coin a x.1 * coin b x.2 := by
  obtain ⟨i, j⟩ := x
  fin_cases i <;> fin_cases j <;> rw [mass, amplitudes] <;>
      norm_num [amps, z, coin, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- Cooperation uses angle zero and defection uses angle $\pi$. -/
private def angle (coop : Bool) : ℝ :=
  if coop then 0 else Real.pi

private lemma classicalPay (g : ℝ) (a b : Bool) :
    alice g (angle a) 0 (angle b) 0 =
        MathlibExt.GameTheory.RepeatedPrisonersDilemma.Payoffs.classic.stage a b ∧
      bob g (angle a) 0 (angle b) 0 =
        MathlibExt.GameTheory.RepeatedPrisonersDilemma.Payoffs.classic.stage b a :=
  by
  unfold alice bob; simp_rw [classicalRows]
  cases a <;> cases b <;>
    norm_num [angle, coin, MathlibExt.GameTheory.RepeatedPrisonersDilemma.Payoffs.stage,
      MathlibExt.GameTheory.RepeatedPrisonersDilemma.Payoffs.classic]

/-- Expected reward of a unilateral deviation against the quantum move. -/
private def gain (θ φ : ℝ) :=
  Real.cos (θ / 2) ^ 2 * (3 * Real.sin φ ^ 2 + Real.cos φ ^ 2)

private lemma vsQ {g : ℝ} (hc : Real.cos g = 0) (hs : Real.sin g ^ 2 = 1) (a u : ℝ) :
    alice g a u 0 (Real.pi / 2) = gain a u ∧ bob g 0 (Real.pi / 2) a u = gain a u := by
  unfold alice bob gain mass; simp_rw [amplitudes]
  norm_num [amps, z, hc, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  linear_combination (Real.cos u) ^ 2 * (Real.cos (a / 2)) ^ 2 * hs

private lemma gainQ : gain 0 (Real.pi / 2) = 3 := by norm_num [gain]

private lemma best (a u : ℝ) : gain a u ≤ 3 := by
  have s := Real.cos_sq_add_sin_sq u; have t := Real.cos_sq_add_sin_sq (a / 2)
  have hu : 3 * Real.sin u ^ 2 + Real.cos u ^ 2 ≤ 3 := by
    nlinarith [sq_nonneg (Real.cos u)]
  unfold gain
  calc
    _ ≤ Real.cos (a / 2) ^ 2 * 3 := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    _ ≤ _ := by nlinarith [sq_nonneg (Real.sin (a / 2))]

/-- **The local qubit strategy.** The two parameters of $U(\theta,\varphi)$ are a rotation
angle $0\le\theta\le\pi$ and a phase $0\le\varphi\le\pi/2$. Its first row is
$(e^{i\varphi}\cos(\theta/2),\sin(\theta/2))$, and its second is
$(-\sin(\theta/2), e^{-i\varphi}\cos(\theta/2))$. The matrix also makes sense for arbitrary
real angles; the strategy bounds enter the equilibrium statement.

Source: J. Eisert, M. Wilkens and M. Lewenstein, *Quantum Games and Quantum Strategies*,
Phys. Rev. Lett. 83 (1999), 3077, [DOI](https://doi.org/10.1103/PhysRevLett.83.3077), read in
[arXiv:quant-ph/9806088v4, (1)–(8), p. 2](https://arxiv.org/pdf/quant-ph/9806088v4#page=2). -/
def strategyGate (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let p := Complex.exp ((φ : ℂ) * I) * (Real.cos (θ / 2) : ℂ)
  !![p, (Real.sin (θ / 2) : ℂ); -(Real.sin (θ / 2) : ℂ), star p]

/-- **Entangling gate.** The operator $D$ for defection sends $|0\rangle$ to $-|1\rangle$
and $|1\rangle$ to $|0\rangle$. The referee uses $J(\gamma)=\exp(-i\gamma D\otimes D/2)$,
with $0\le\gamma\le\pi/2$ in the game. The sign is that of (7) in the version cited below.

Source: J. Eisert, M. Wilkens and M. Lewenstein, *Quantum Games and Quantum Strategies*,
Phys. Rev. Lett. 83 (1999), 3077, [DOI](https://doi.org/10.1103/PhysRevLett.83.3077), read in
[arXiv:quant-ph/9806088v4, (1)–(8), p. 2](https://arxiv.org/pdf/quant-ph/9806088v4#page=2). -/
def entangler (γ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  NormedSpace.exp ((((-γ / 2 : ℝ) : ℂ) * I) • (D ⊗ₖ D))

private lemma strat (a u : ℝ) : strategyGate a u = move a u := by
  unfold strategyGate move localM; rw [phase_eq]

private lemma ent (γ : ℝ) : entangler γ = gate (-γ) := gateExp (-γ)

/-- **Closed form of the entangler and unitarity of the gates.** Writing $D$ for the defect
matrix and $I$ for the identity, $J(\gamma)=\cos(\gamma/2) I-i\sin(\gamma/2)D\otimes D$.
Changing $\gamma$ to $-\gamma$ reverses the sign in the exponential. Both the entangler and
the two-parameter strategy matrix are unitary.

Source: J. Eisert, M. Wilkens and M. Lewenstein, *Quantum Games and Quantum Strategies*,
Phys. Rev. Lett. 83 (1999), 3077, [DOI](https://doi.org/10.1103/PhysRevLett.83.3077), read in
[arXiv:quant-ph/9806088v4, (1)–(8), p. 2](https://arxiv.org/pdf/quant-ph/9806088v4#page=2).
The closed matrix-exponential evaluation is derived here. -/
lemma gate_formulas (γ θ φ : ℝ) :
    let D : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    entangler γ = (Real.cos (γ / 2) : ℂ) • 1 - (I * (Real.sin (γ / 2) : ℂ)) • (D ⊗ₖ D) ∧
    entangler (-γ) = NormedSpace.exp ((((γ / 2 : ℝ) : ℂ) * I) • (D ⊗ₖ D)) ∧
    (entangler γ)ᴴ * entangler γ = 1 ∧ entangler γ * (entangler γ)ᴴ = 1 ∧
    (strategyGate θ φ)ᴴ * strategyGate θ φ = 1 ∧ strategyGate θ φ * (strategyGate θ φ)ᴴ = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [ent, gate, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul]
    rfl
  · simp only [entangler, neg_neg]
  · rw [ent, strat]; exact ⟨(unitJ _).1, (unitJ _).2, unitU _ _⟩

/-! ## B. Circuit probabilities and the classical sector -/

/-- **Born law of the two-qubit game.** Start with $|00\rangle$, entangle the qubits, apply
Alice's $U(a,u)$ and Bob's $U(b,v)$ on their respective qubits, and apply the adjoint of the
entangler. The probability of the two-bit outcome $x$ is its final squared absolute amplitude.
Bit zero denotes cooperation and bit one denotes defection.

Source: J. Eisert, M. Wilkens and M. Lewenstein, *Quantum Games and Quantum Strategies*,
Phys. Rev. Lett. 83 (1999), 3077, [DOI](https://doi.org/10.1103/PhysRevLett.83.3077), read in
[arXiv:quant-ph/9806088v4, (1)–(8), p. 2](https://arxiv.org/pdf/quant-ph/9806088v4#page=2). -/
def outcomeProbability (γ a u b v : ℝ) (x : Fin 2 × Fin 2) : ℝ :=
  let J := entangler γ
  let f := Jᴴ *ᵥ ((strategyGate a u ⊗ₖ strategyGate b v) *ᵥ (J *ᵥ Pi.single (0, 0) 1))
  Complex.normSq (f x)

private lemma probEq (γ a u b v : ℝ) (x : K) :
    outcomeProbability γ a u b v x = mass (-γ) a u b v x := by
  simp only [outcomeProbability, ent, strat, mass, state]

/-- **Four normalized game probabilities.** Let $p=e^{iu}\cos(a/2)$, $q=e^{iv}\cos(b/2)$,
$s=\sin(a/2)$, $t=\sin(b/2)$, $c=\cos\gamma$ and $h=-\sin\gamma$. The four Born probabilities
are the squared absolute values, in the order $CC,CD,DC,DD$, of $\Re(pq)+ic\Im(pq)$,
$-t\Re p+hs\Im q-ict\Im p$, $-s\Re q+ht\Im p-ics\Im q$, and $st+h\Im(pq)$.
They form a nonnegative distribution of total mass one.

Source: J. Eisert, M. Wilkens and M. Lewenstein, *Quantum Games and Quantum Strategies*,
Phys. Rev. Lett. 83 (1999), 3077, [DOI](https://doi.org/10.1103/PhysRevLett.83.3077), read in
[arXiv:quant-ph/9806088v4, (1)–(8), p. 2](https://arxiv.org/pdf/quant-ph/9806088v4#page=2).
The general four-entry formula for the sign in (7) is derived here. -/
lemma outcome_law (γ a u b v : ℝ) :
    let p := Complex.exp ((u : ℂ) * I) * (Real.cos (a / 2) : ℂ)
    let q := Complex.exp ((v : ℂ) * I) * (Real.cos (b / 2) : ℂ)
    let s := Real.sin (a / 2); let t := Real.sin (b / 2)
    let c := Real.cos γ; let h := -Real.sin γ
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      !![⟨(p * q).re, c * (p * q).im⟩, ⟨-t * p.re + h * s * q.im, -c * t * p.im⟩;
         ⟨-s * q.re + h * t * p.im, -c * s * q.im⟩, ⟨s * t + h * (p * q).im, 0⟩]
    (∀ x, outcomeProbability γ a u b v x = Complex.normSq (A x.1 x.2)) ∧
    (∀ x, 0 ≤ outcomeProbability γ a u b v x) ∧ (∑ x, outcomeProbability γ a u b v x) = 1 := by
  dsimp only
  refine ⟨?_, fun _ ↦ Complex.normSq_nonneg _, ?_⟩
  · intro x; rw [probEq, mass, amplitudes, Real.cos_neg, Real.sin_neg, phase_eq, phase_eq]; rfl
  · simp only [probEq]; exact normalized _ _ _ _ _

/-- **Expected payoff in the EWL game.** Mutual cooperation earns three for both players;
mutual defection earns one. At a mismatched outcome the defector earns five and the cooperator
zero. Weighting these four outcomes by their Born probabilities gives the expected payoff,
with player zero Alice and player one Bob.

Source: J. Eisert, M. Wilkens and M. Lewenstein, *Quantum Games and Quantum Strategies*,
Phys. Rev. Lett. 83 (1999), 3077, [DOI](https://doi.org/10.1103/PhysRevLett.83.3077), read in
[arXiv:quant-ph/9806088v4, Table I, p. 1](https://arxiv.org/pdf/quant-ph/9806088v4#page=1),
and (2), p. 2. -/
def payoff (γ a u b v : ℝ) (i : Fin 2) : ℝ :=
  let P := outcomeProbability γ a u b v
  3 * P (0, 0) + 5 * (if i = 0 then P (1, 0) else P (0, 1)) + P (1, 1)

private lemma payA (γ a u b v : ℝ) : payoff γ a u b v 0 = alice (-γ) a u b v := by
  simp only [payoff, ite_true, probEq, alice]
private lemma payB (γ a u b v : ℝ) : payoff γ a u b v 1 = bob (-γ) a u b v := by
  simp [payoff, probEq, bob]

/-- **Classical recovery at any entanglement angle.** With both phases zero, the outcomes are
independent biased coins with cooperation probabilities $\cos^2(a/2)$ and $\cos^2(b/2)$.
In particular $C=U(0,0)$ and $D=U(\pi,0)$ reproduce the classical prisoner's dilemma payoff
table for both players, at every $\gamma$.

Source: J. Eisert, M. Wilkens and M. Lewenstein, *Quantum Games and Quantum Strategies*,
Phys. Rev. Lett. 83 (1999), 3077, [DOI](https://doi.org/10.1103/PhysRevLett.83.3077), read in
[arXiv:quant-ph/9806088v4, (1)–(8), p. 2](https://arxiv.org/pdf/quant-ph/9806088v4#page=2).
See also the payoff table on p. 1. -/
theorem classical_recovery (γ : ℝ) :
    (∀ a b (x : Fin 2 × Fin 2), outcomeProbability γ a 0 b 0 x =
      (if x.1 = 0 then Real.cos (a / 2)^2 else Real.sin (a / 2)^2) *
      (if x.2 = 0 then Real.cos (b / 2)^2 else Real.sin (b / 2)^2)) ∧
    ∀ A B : Bool, let a := if A then (0 : ℝ) else Real.pi
      let b := if B then (0 : ℝ) else Real.pi
      payoff γ a 0 b 0 0 = RepeatedPrisonersDilemma.Payoffs.classic.stage A B ∧
      payoff γ a 0 b 0 1 = RepeatedPrisonersDilemma.Payoffs.classic.stage B A := by
  refine ⟨fun a b x ↦ (probEq _ _ _ _ _ _).trans (classicalRows _ _ _ _), ?_⟩
  intro A B; dsimp only; rw [payA, payB]; exact classicalPay _ A B

/-! ## C. Unilateral deviations and the restricted Nash equilibrium -/

/-- **Payoff against the quantum move.** At maximal entanglement either player's expected
payoff for playing $U(\theta,\varphi)$ against $Q=U(0,\pi/2)$ is
$\cos^2(\theta/2)(3\sin^2\varphi+\cos^2\varphi)\le3$. The same expression holds after
reversing the sign convention in the entangler; that case is proved here.

Source: J. Eisert, M. Wilkens and M. Lewenstein, *Quantum Games and Quantum Strategies*,
Phys. Rev. Lett. 83 (1999), 3077, [DOI](https://doi.org/10.1103/PhysRevLett.83.3077), read in
[arXiv:quant-ph/9806088v4, unilateral deviation at maximal entanglement,
p. 3](https://arxiv.org/pdf/quant-ph/9806088v4#page=3). -/
theorem deviation_payoffs (γ θ φ : ℝ) (hg : γ = Real.pi / 2 ∨ γ = -(Real.pi / 2)) :
    let r := Real.cos (θ / 2)^2 * (3 * Real.sin φ^2 + Real.cos φ^2)
    payoff γ θ φ 0 (Real.pi / 2) 0 = r ∧ payoff γ 0 (Real.pi / 2) θ φ 1 = r ∧ r ≤ 3 := by
  rw [payA, payB]; have hc : Real.cos (-γ) = 0 := by rcases hg with rfl | rfl <;> simp
  have hs : Real.sin (-γ)^2 = 1 := by rcases hg with rfl | rfl <;> norm_num
  exact ⟨(vsQ hc hs θ φ).1, (vsQ hc hs θ φ).2, best θ φ⟩

/-- **Restricted strategy space.** One player chooses the rotation and phase angles in the
closed rectangle $[0,\pi]\times[0,\pi/2]$ defining EWL's two-parameter family, not an
arbitrary single-qubit unitary.

Source: J. Eisert, M. Wilkens and M. Lewenstein, *Quantum Games and Quantum Strategies*,
Phys. Rev. Lett. 83 (1999), 3077, [DOI](https://doi.org/10.1103/PhysRevLett.83.3077), read in
[arXiv:quant-ph/9806088v4, (1)–(8), p. 2](https://arxiv.org/pdf/quant-ph/9806088v4#page=2). -/
abbrev Strategy := Set.Icc (0 : ℝ) Real.pi × Set.Icc (0 : ℝ) (Real.pi / 2)

/-- **The quantum move.** In the restricted angle space $Q$ has parameters $(0,\pi/2)$,
so its strategy matrix is diagonal with entries $i,-i$.

Source: J. Eisert, M. Wilkens and M. Lewenstein, *Quantum Games and Quantum Strategies*,
Phys. Rev. Lett. 83 (1999), 3077, [DOI](https://doi.org/10.1103/PhysRevLett.83.3077), read in
[arXiv:quant-ph/9806088v4, (1)–(8), p. 2](https://arxiv.org/pdf/quant-ph/9806088v4#page=2). -/
def quantumMove : Strategy :=
  (⟨0, le_rfl, Real.pi_pos.le⟩, ⟨Real.pi / 2, by positivity, le_rfl⟩)

/-- **Mutual quantum play is a restricted Nash equilibrium.** At $\gamma=\pi/2$, both
players earn three by playing $Q=U(0,\pi/2)$. Neither can improve by changing their own
strategy within the entire two-angle rectangle while the other continues to play $Q$.
No claim of uniqueness or of equilibrium over all $SU(2)$ strategies is made.

Source: J. Eisert, M. Wilkens and M. Lewenstein, *Quantum Games and Quantum Strategies*,
Phys. Rev. Lett. 83 (1999), 3077, [DOI](https://doi.org/10.1103/PhysRevLett.83.3077), read in
[arXiv:quant-ph/9806088v4, unilateral deviation at maximal entanglement,
p. 3](https://arxiv.org/pdf/quant-ph/9806088v4#page=3). -/
theorem mutual_quantum_nash :
    let g := fun (i : Fin 2) (s : Fin 2 → Strategy) ↦ payoff (Real.pi / 2)
      (s 0).1 (s 0).2 (s 1).1 (s 1).2 i
    (∀ i, g i (fun _ ↦ quantumMove) = 3) ∧
      DominantStrategy.IsNash g (fun _ ↦ quantumMove) := by
  let γ := Real.pi / 2
  have h (a u : ℝ) := deviation_payoffs γ a u (Or.inl rfl)
  have eq (i : Fin 2) : payoff γ 0 (Real.pi / 2) 0 (Real.pi / 2) i = 3 := by
    fin_cases i
    · exact (h 0 _).1.trans gainQ
    · exact (h 0 _).2.1.trans gainQ
  refine ⟨eq, ?_⟩; intro i m
  fin_cases i
  · change payoff γ m.1 m.2 0 (Real.pi / 2) 0 ≤ payoff γ 0 (Real.pi / 2) 0 (Real.pi / 2) 0
    rw [eq]; exact (h m.1 m.2).1.le.trans (h m.1 m.2).2.2
  · change payoff γ 0 (Real.pi / 2) m.1 m.2 1 ≤ payoff γ 0 (Real.pi / 2) 0 (Real.pi / 2) 1
    rw [eq]; exact (h m.1 m.2).2.1.le.trans (h m.1 m.2).2.2

end QuantumDilemma
