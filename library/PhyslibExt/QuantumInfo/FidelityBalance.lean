/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.MState
import QuantumInfo.ForMathlib.Majorization
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Banaszek's fidelity balance for a finite pure-state ensemble

Single-copy state estimation and preservation obey a sharp trade-off for any weighted ensemble
with the projective two-design second moment.

## i. Overview

In dimension $d\ge2$, prepare a normalized pure ket $x_s$ with probability $p_s$. The only
averaging assumption is a matrix identity on two copies. With $\rho_s=|x_s\rangle\langle x_s|$
and $W$ the swap, it reads $\sum_s p_s\rho_s\otimes\rho_s=(I+W)/(d(d+1))$. No integration or
sampling assumption is needed. Apply a finite Kraus instrument $\sum_r A_r^*A_r=I$ and
choose a normalized pure guess $h_r$ for each outcome. Let $F$ be the mean fidelity of the
output with its input and $G$ the mean fidelity of the guess with that input, both weighted
by the Born probability of the outcome. Then
$$
\sqrt{F-1/(d+1)}\le \sqrt{G-1/(d+1)}+\sqrt{(d-1)(2/(d+1)-G)}.
$$
This bound holds for *any* guesses. For a fixed instrument a top eigenket of each effect
$A_r^*A_r$ is an optimal guess. Every optimal estimation fidelity between $1/d$ and $2/(d+1)$
is attained on the boundary by an explicit diagonal instrument. The identity channel with no
informative outcome has $F=1$, $G=1/d$; measuring in the computational basis, repreparing the
observed basis state and also using it as the guess has $F=G=2/(d+1)$.

## ii. Key results

* `FidelityBalance.fidelity_formulas` evaluates both operational averages from the second moment.
* `FidelityBalance.fidelity_balance` gives the trade-off for arbitrary instruments and guesses.
* `FidelityBalance.optimal_guesses` attains the largest estimation fidelity for a fixed instrument.
* `FidelityBalance.attains_target` reaches equality at any allowed optimal estimation fidelity.

## iii. Table of contents

* A. Weighted second moment and fidelity averages
* B. The sharp inequality and optimal guesses
* C. Diagonal instruments attaining the boundary

## iv. References

K. Banaszek, *Fidelity balance in quantum operations*, Phys. Rev. Lett. 86 (2001), 1366,
[DOI](https://doi.org/10.1103/PhysRevLett.86.1366), read in
[arXiv:quant-ph/0003123v2](https://arxiv.org/pdf/quant-ph/0003123v2): (1)–(3), p. 1;
(4)–(15), p. 2; (16)–(26), p. 3. The paper uses the unitarily invariant mean and credits
its moment identity (7) to its reference [6], K. Banaszek, *Optimal quantum teleportation
with an arbitrary pure state*, Phys. Rev. A 62, 024301 (2000), arXiv:quant-ph/0002088v1
(not read; unverified). The finite weighted two-design formulation and the inequality for
arbitrary guesses are derived here.
-/

@[expose] public section

noncomputable section

open Matrix Complex Finset
open scoped Kronecker Matrix ComplexOrder

namespace FidelityBalance

/-! ## A. Weighted second moment and fidelity averages -/

/-- Complex matrices on a register of the given finite dimension. -/
private abbrev M (n : ℕ) :=
  Matrix (Fin n) (Fin n) ℂ

/-- Pure density matrix of a normalized ket. -/
private def ρ {n : ℕ} (x : Ket (Fin n)) : M n :=
  (MState.pure x).m

/-- Denominator of the pure-state second moment. -/
private def D (n : ℕ) : ℝ :=
  n * (n + 1)

/-- Permutation that interchanges the two computational basis labels. -/
private def swap (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  .of fun x y ↦ if (x.2, x.1) = y then 1 else 0

/-- **Pure-state second moment.** A finite ensemble of normalized kets $x_s$ with
probabilities $p_s$ has the projective two-design moment in dimension $d$ when the mean of
$\rho_s\otimes\rho_s$, with $\rho_s=|x_s\rangle\langle x_s|$, is $(I+W)/(d(d+1))$. Here $W$
swaps the two copies. This is an exact matrix identity, not an assumption that the ensemble
is sampled from a continuous measure.

Source: K. Banaszek, *Fidelity balance in quantum operations*, Phys. Rev. Lett. 86 (2001), 1366,
[DOI](https://doi.org/10.1103/PhysRevLett.86.1366), read in
[arXiv:quant-ph/0003123v2](https://arxiv.org/pdf/quant-ph/0003123v2#page=2), (6)–(7), p. 2.
The finite ensemble hypothesis is defined here. -/
def HasSwapMoment {s : Type*} [Fintype s] {n : ℕ} (p : ProbDistribution s)
    (x : s → Ket (Fin n)) : Prop :=
  let W : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
    .of fun u v ↦ if (u.2, u.1) = v then 1 else 0
  (∑ i, ((p i : ℝ) : ℂ) • ((MState.pure (x i)).m ⊗ₖ (MState.pure (x i)).m)) =
    (((n : ℝ) * (n + 1) : ℝ) : ℂ)⁻¹ • (1 + W)

private lemma swaptr {n : ℕ} (X Y : M n) : ((X ⊗ₖ Y) * swap n).trace = (X * Y).trace := by
  have each (a b : Fin n) : ((X ⊗ₖ Y) * swap n) (a, b) (a, b) = X a b * Y b a := by
    simp [Matrix.mul_apply, swap, mul_ite,
      show ∀ u : Fin n × Fin n, (u.2, u.1) = (a, b) ↔ u = (b, a) from fun ⟨k, l⟩ ↦ by
          simp [and_comm]]
  change (∑ u : Fin n × Fin n, ((X ⊗ₖ Y) * swap n) u u) = _; rw [Fintype.sum_prod_type]
  simp_rw [each]; rfl

private lemma contract {n : ℕ} {s : Type*} [Fintype s] (p : ProbDistribution s)
    (x : s → Ket (Fin n)) (h : HasSwapMoment p x) (X Y : M n) :
    (∑ i, ((p i : ℝ) : ℂ) * ((X * ρ (x i)).trace * (Y * ρ (x i)).trace)) =
      (D n : ℂ)⁻¹ * (X.trace * Y.trace + (X * Y).trace) := by
  change (∑ i, ((p i : ℝ) : ℂ) • (ρ (x i) ⊗ₖ ρ (x i))) = (D n : ℂ)⁻¹ • (1 + swap n) at h
  have e := congrArg (fun T ↦ ((X ⊗ₖ Y) * T).trace) h
  simpa only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.mul_add, Matrix.mul_one,
    Matrix.trace_add, swaptr, smul_eq_mul] using e

/-- **Contraction of the second moment.** For a finite weighted pure-state ensemble with
the swap moment in dimension $d$, and arbitrary complex square matrices $X,Y$, the mean of
$\operatorname{tr}(X\rho_s)\operatorname{tr}(Y\rho_s)$ equals
$(\operatorname{tr}X\operatorname{tr}Y+\operatorname{tr}(XY))/(d(d+1))$.

Source: K. Banaszek, *Fidelity balance in quantum operations*, Phys. Rev. Lett. 86 (2001), 1366,
[DOI](https://doi.org/10.1103/PhysRevLett.86.1366), read in
[arXiv:quant-ph/0003123v2](https://arxiv.org/pdf/quant-ph/0003123v2#page=2), (6)–(7), p. 2.
The paper credits the invariant-measure identity (7) to its reference [6], K. Banaszek,
*Optimal quantum teleportation with an arbitrary pure state*, Phys. Rev. A 62, 024301 (2000),
arXiv:quant-ph/0002088v1 (not read; unverified); the weighted-ensemble contraction is derived
here. -/
lemma moment_contraction {n : ℕ} {s : Type*} [Fintype s] (p : ProbDistribution s)
    (x : s → Ket (Fin n)) (h : HasSwapMoment p x) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i, ((p i : ℝ) : ℂ) * ((X * (MState.pure (x i)).m).trace *
      (Y * (MState.pure (x i)).m).trace)) =
    (((n : ℝ) * (n + 1) : ℝ) : ℂ)⁻¹ * (X.trace * Y.trace + (X * Y).trace) :=
  contract p x h X Y

private lemma rh {n : ℕ} (x : Ket (Fin n)) : (ρ x)ᴴ = ρ x :=
  (MState.pure x).M.H

private lemma r2 {n : ℕ} (x : Ket (Fin n)) : ρ x * ρ x = ρ x :=
  MState.pure_mul_self x

private lemma rt {n : ℕ} (x : Ket (Fin n)) : (ρ x).trace = 1 :=
  (MState.pure x).tr'

/-- Input-output transition amplitude before branch normalization. -/
private def ip {n : ℕ} (A : M n) (x : Ket (Fin n)) :=
  star x.vec ⬝ᵥ (A *ᵥ x.vec)

private lemma ev {n : ℕ} (A : M n) (x : Ket (Fin n)) : (A * ρ x).trace = ip A x := by
  change (A * vecMulVec x.vec (star x.vec)).trace = _
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]; rfl

/-- Squared Euclidean norm of a finite complex vector. -/
private def v2 {d : Type*} [Fintype d] (v : d → ℂ) : ℝ :=
  ∑ i, Complex.normSq (v i)

private lemma v2cast {d : Type*} [Fintype d] (v : d → ℂ) : (v2 v : ℂ) = star v ⬝ᵥ v :=
  by simp [v2, dotProduct, Complex.normSq_eq_conj_mul_self]

/-- Squared Hilbert–Schmidt norm in computational coordinates. -/
private def hs2 {n : ℕ} (A : M n) : ℝ :=
  v2 (fun x : Fin n × Fin n ↦ A x.1 x.2)

private lemma hstr {n : ℕ} (A : M n) : (hs2 A : ℂ) = (Aᴴ * A).trace := by
  rw [hs2, v2cast]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  rw [Finset.sum_comm]

private lemma ipE {n : ℕ} (A : M n) (x : Ket (Fin n)) :
    ((Aᴴ * A) * ρ x).trace = (v2 (A *ᵥ x.vec) : ℂ) := by
  rw [ev, v2cast, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rfl

private lemma innerP {n : ℕ} (h x : Ket (Fin n)) :
    (ρ h * ρ x).trace = (Complex.normSq (Braket.dot (h : Bra (Fin n)) x) : ℂ) := by
  rw [ev, Complex.normSq_eq_conj_mul_self]
  change
    star x.vec ⬝ᵥ ((vecMulVec h.vec (star h.vec)) *ᵥ x.vec) =
      star (star h.vec ⬝ᵥ x.vec) * (star h.vec ⬝ᵥ x.vec)
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul, star_dotProduct]; simp [dotProduct_comm]

private lemma ipadj {n : ℕ} (A : M n) (x : Ket (Fin n)) :
    (Aᴴ * ρ x).trace = star ((A * ρ x).trace) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, rh, Matrix.trace_mul_comm]

/-- **Mean output fidelity.** For a finite ensemble of normalized pure inputs, weight each
input by its preparation probability. For a trace-preserving family of outcome operators $A_r$,
the outcome-weighted squared fidelity with the input $x$ is $\sum_r|\langle x|A_r|x\rangle|^2$.
This expression is defined also on zero-probability branches, without dividing by their weights.

Source: K. Banaszek, *Fidelity balance in quantum operations*, Phys. Rev. Lett. 86 (2001), 1366,
[DOI](https://doi.org/10.1103/PhysRevLett.86.1366), read in
[arXiv:quant-ph/0003123v2](https://arxiv.org/pdf/quant-ph/0003123v2#page=2), (4)–(11), p. 2.
The finite ensemble average is defined here. -/
def outputMean {n : ℕ} {s r : Type*} [Fintype s] [Fintype r] (p : ProbDistribution s)
    (x : s → Ket (Fin n)) (A : r → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, (p i : ℝ) * ∑ j, Complex.normSq (star (x i).vec ⬝ᵥ (A j *ᵥ (x i).vec))

/-- **Mean estimation fidelity.** Given a normalized pure guess $h_r$ for each outcome
of a finite Kraus instrument, an input $x$ contributes
$\sum_r\|A_r x\|^2|\langle h_r|x\rangle|^2$. Average this expression over the given finite
ensemble with its preparation probabilities. No optimality of the guesses is assumed.

Source: K. Banaszek, *Fidelity balance in quantum operations*, Phys. Rev. Lett. 86 (2001), 1366,
[DOI](https://doi.org/10.1103/PhysRevLett.86.1366), read in
[arXiv:quant-ph/0003123v2](https://arxiv.org/pdf/quant-ph/0003123v2#page=2), (4)–(11), p. 2.
The finite ensemble average is defined here. -/
def estimateMean {n : ℕ} {s r : Type*} [Fintype s] [Fintype r] (p : ProbDistribution s)
    (x : s → Ket (Fin n)) (A : r → Matrix (Fin n) (Fin n) ℂ) (h : r → Ket (Fin n)) : ℝ :=
  ∑ i,
    (p i : ℝ) *
      ∑ j, (∑ k, Complex.normSq ((A j *ᵥ (x i).vec) k)) *
        Complex.normSq (Braket.dot (h j : Bra (Fin n)) (x i))

/-- Sum of squared traces across Kraus outcomes. -/
private def f {n : ℕ} {r : Type*} [Fintype r] (A : r → M n) : ℝ :=
  ∑ j, Complex.normSq (A j).trace

/-- Sum of squared output norms on the proposed guesses. -/
private def g {n : ℕ} {r : Type*} [Fintype r] (A : r → M n) (h : r → Ket (Fin n)) : ℝ :=
  ∑ j, v2 (A j *ᵥ (h j).vec)

private lemma complete {n : ℕ} {r : Type*} [Fintype r] (A : r → M n)
    (ht : ∑ j, (A j)ᴴ * A j = 1) : (∑ j, hs2 (A j)) = n := by
  apply Complex.ofReal_injective; push_cast
  simp only [hstr, ← Matrix.trace_sum, ht, Matrix.trace_one, Fintype.card_fin]

private lemma ff {n : ℕ} {s r : Type*} [Fintype s] [Fintype r] (p : ProbDistribution s)
    (x : s → Ket (Fin n)) (hd : HasSwapMoment p x) (A : r → M n) (ht : ∑ j, (A j)ᴴ * A j = 1) :
    outputMean p x A = (n + f A) / D n := by
  have each (B : M n) :
    (∑ i, (p i : ℝ) * Complex.normSq (ip B (x i))) =
      (hs2 B + Complex.normSq B.trace) / D n := by
    apply Complex.ofReal_injective; push_cast
    convert contract p x hd Bᴴ B using 1
    · apply sum_congr rfl; intro i _; rw [ipadj, ev, Complex.normSq_eq_conj_mul_self]
      rfl
    · rw [Matrix.trace_conjTranspose, Complex.normSq_eq_conj_mul_self, hstr,
        Complex.star_def]
      ring
  change (∑ i, (p i : ℝ) * ∑ j, Complex.normSq (ip (A j) (x i))) = _
  simp_rw [Finset.mul_sum]; rw [sum_comm]; simp_rw [each]
  rw [← sum_div, sum_add_distrib, complete A ht]; rfl

private lemma gg {n : ℕ} {s r : Type*} [Fintype s] [Fintype r] (p : ProbDistribution s)
    (x : s → Ket (Fin n)) (hd : HasSwapMoment p x) (A : r → M n) (ht : ∑ j, (A j)ᴴ * A j = 1)
    (h : r → Ket (Fin n)) : estimateMean p x A h = (n + g A h) / D n := by
  have each (B : M n) (v : Ket (Fin n)) :
    (∑ i,
        (p i : ℝ) *
          (v2 (B *ᵥ (x i).vec) * Complex.normSq (Braket.dot (v : Bra (Fin n)) (x i)))) =
      (hs2 B + v2 (B *ᵥ v.vec)) / D n := by
    apply Complex.ofReal_injective; push_cast
    convert contract p x hd (Bᴴ * B) (ρ v) using 1
    · apply sum_congr rfl; intro i _; rw [ipE, innerP]
    · rw [ipE, rt, hstr]; ring
  change (∑ i, (p i : ℝ) * ∑ j, v2 (A j *ᵥ (x i).vec) *
    Complex.normSq (Braket.dot (h j : Bra (Fin n)) (x i))) = _
  simp_rw [Finset.mul_sum]; rw [sum_comm]; simp_rw [each]
  rw [← sum_div, sum_add_distrib, complete A ht]; rfl

/-- **Trace formulas for both fidelity averages.** For a finite weighted pure-state
two-design in dimension $d$, let $A_r$ be a finite Kraus family with $\sum_r A_r^*A_r=I$ and
let $h_r$ be arbitrary normalized guesses. The mean output fidelity is
$(d+\sum_r|\operatorname{tr}A_r|^2)/(d(d+1))$ and the mean estimation fidelity is
$(d+\sum_r\|A_rh_r\|^2)/(d(d+1))$.

Source: K. Banaszek, *Fidelity balance in quantum operations*, Phys. Rev. Lett. 86 (2001), 1366,
[DOI](https://doi.org/10.1103/PhysRevLett.86.1366), read in
[arXiv:quant-ph/0003123v2](https://arxiv.org/pdf/quant-ph/0003123v2#page=2), (4)–(11), p. 2.
The finite weighted two-design specialization is derived here. -/
lemma fidelity_formulas {n : ℕ} {s r : Type*} [Fintype s] [Fintype r] (p : ProbDistribution s)
    (x : s → Ket (Fin n)) (hd : HasSwapMoment p x)
    (A : r → Matrix (Fin n) (Fin n) ℂ) (ht : ∑ j, (A j)ᴴ * A j = 1)
    (h : r → Ket (Fin n)) :
    outputMean p x A = (n + ∑ j, Complex.normSq (A j).trace) / ((n : ℝ) * (n + 1)) ∧
    estimateMean p x A h = (n + ∑ j, ∑ k, Complex.normSq ((A j *ᵥ (h j).vec) k)) /
      ((n : ℝ) * (n + 1)) := ⟨ff p x hd A ht, gg p x hd A ht h⟩

/-! ## B. The sharp inequality and optimal guesses -/

private lemma vn {d : Type*} [Fintype d] (v : d → ℂ) : 0 ≤ v2 v :=
  sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

private lemma hsn {n : ℕ} (X : M n) : 0 ≤ hs2 X :=
  vn _

private lemma hsCS {n : ℕ} (X Y : M n) :
    ‖(Xᴴ * Y).trace‖ ≤ Real.sqrt (hs2 X) * Real.sqrt (hs2 Y) := by
  have eq : (Xᴴ * Y).trace = ∑ u : Fin n × Fin n, star (X u.1 u.2) * Y u.1 u.2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    rw [sum_comm]
  rw [eq]; apply (norm_sum_le _ _).trans
  simpa only [norm_mul, norm_star, hs2, v2, Complex.normSq_eq_norm_sq] using
    (Real.sum_mul_le_sqrt_mul_sqrt univ (fun u : Fin n × Fin n ↦ ‖X u.1 u.2‖)
      (fun u ↦ ‖Y u.1 u.2‖))

private lemma projtrace {n : ℕ} (A P : M n) (hH : Pᴴ = P) (hI : P * P = P) :
    (hs2 (A * P) : ℂ) = (Aᴴ * A * P).trace ∧
      ‖(A * P).trace‖ ≤ Real.sqrt (hs2 P) * Real.sqrt (hs2 (A * P)) := by
  -- Idempotence moves the projector between the trace and its compressed operator.
  have move (B : M n) : (P * (B * P)).trace = (B * P).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hI]
  constructor
  · rw [hstr, Matrix.conjTranspose_mul, hH]; convert move (Aᴴ * A) using 1
    simp only [Matrix.mul_assoc]
  · simpa only [hH, move] using hsCS P (A * P)

private lemma splitNorm {n : ℕ} (A : M n) (v : Ket (Fin n)) :
    let P := ρ v
    let Q := 1 - P
    hs2 (A * P) = v2 (A *ᵥ v.vec) ∧
      hs2 (A * Q) = hs2 A - v2 (A *ᵥ v.vec) ∧
        ‖A.trace‖ ≤
          Real.sqrt (v2 (A *ᵥ v.vec)) +
            Real.sqrt ((n : ℝ) - 1) * Real.sqrt (hs2 (A * Q)) := by
  let P := ρ v; let Q := 1 - P; have ph : Pᴴ = P := rh v; have pi : P * P = P := r2 v
  have qh : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, ph]
  have qi : Q * Q = Q := by simp [Q, Matrix.sub_mul, Matrix.mul_sub, pi]
  obtain ⟨eA, bA⟩ := projtrace A P ph pi; obtain ⟨eB, bB⟩ := projtrace A Q qh qi
  have a : hs2 (A * P) = v2 (A *ᵥ v.vec) :=
    Complex.ofReal_injective (eA.trans (ipE A v))
  have b : hs2 (A * Q) = hs2 A - v2 (A *ᵥ v.vec) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sub, eB, hstr, ← ipE]
    simp [Q, P, Matrix.mul_sub, Matrix.trace_sub]
  have p : hs2 P = 1 := by
    apply Complex.ofReal_injective; rw [hstr, ph, pi, rt]
    norm_num
  have q : hs2 Q = (n : ℝ) - 1 := by
    apply Complex.ofReal_injective; rw [hstr, qh, qi]
    simp [Q, P, Matrix.trace_sub, rt]
  have sum : A * P + A * Q = A := by simp [Q, Matrix.mul_sub]
  refine ⟨a, b, ?_⟩; change ‖A.trace‖ ≤ _ + Real.sqrt _ * Real.sqrt (hs2 (A * Q))
  calc
    ‖A.trace‖ = ‖(A * P).trace + (A * Q).trace‖ := by rw [← Matrix.trace_add, sum]
    _ ≤ _ :=
      (norm_add_le _ _).trans
        (add_le_add (by simpa only [p, Real.sqrt_one, one_mul, a] using bA)
          (by simpa only [q] using bB))

private lemma global {n : ℕ} {r : Type*} [Fintype r] (hn : 2 ≤ n) (A : r → M n)
    (ht : ∑ j, (A j)ᴴ * A j = 1) (h : r → Ket (Fin n)) :
    0 ≤ g A h ∧
      g A h ≤ n ∧
        Real.sqrt (f A) ≤ Real.sqrt (g A h) + Real.sqrt (((n : ℝ) - 1) * (n - g A h)) := by
  -- Split each outcome along the guessed ray and its orthogonal complement.
  let a := fun j ↦ v2 (A j *ᵥ (h j).vec); let b := fun j ↦ hs2 (A j * (1 - ρ (h j)))
  let c := Real.sqrt ((n : ℝ) - 1)
  have an j : 0 ≤ a j := vn _; have bn j : 0 ≤ b j := hsn _
  have cn : 0 ≤ c := Real.sqrt_nonneg _
  have asum : ∑ j, a j = g A h := rfl
  have bsum : ∑ j, b j = (n : ℝ) - g A h := by
    calc
      _ = ∑ j, (hs2 (A j) - a j) := sum_congr rfl fun j _ ↦ (splitNorm (A j) (h j)).2.1
      _ = _ := by rw [sum_sub_distrib, asum, complete A ht]
  have gn : 0 ≤ g A h := sum_nonneg fun i _ ↦ an i
  have nn : 0 ≤ (n : ℝ) - g A h := bsum ▸ sum_nonneg (s := univ) (fun i _ ↦ bn i)
  have cs := Real.sum_sqrt_mul_sqrt_le univ an bn; rw [asum, bsum] at cs
  have sqr (j : r) :
    Complex.normSq (A j).trace ≤
      a j + c ^ 2 * b j + (2 * c) * (Real.sqrt (a j) * Real.sqrt (b j)) := by
    have t := (splitNorm (A j) (h j)).2.2
    change ‖(A j).trace‖ ≤ Real.sqrt (a j) + c * Real.sqrt (b j) at t
    rw [Complex.normSq_eq_norm_sq]
    calc
      _ ≤ (Real.sqrt (a j) + c * Real.sqrt (b j)) ^ 2 := by gcongr
      _ = _ := by ring_nf; rw [Real.sq_sqrt (an j), Real.sq_sqrt (bn j)]; ring
  refine ⟨gn, by linarith, ?_⟩
  rw [Real.sqrt_mul
      (by apply sub_nonneg.mpr; exact_mod_cast (by omega : 1 ≤ n) : 0 ≤ (n : ℝ) - 1)]
  change Real.sqrt (f A) ≤ Real.sqrt _ + c * Real.sqrt _
  apply Real.sqrt_le_iff.mpr; constructor
  · positivity
  · have ub := Finset.sum_le_sum (s := univ) (fun j _ ↦ sqr j)
    simp only [sum_add_distrib, ← Finset.mul_sum, asum, bsum] at ub
    calc
      f A ≤ _ := ub
      _ ≤
          g A h + c ^ 2 * (n - g A h) +
            (2 * c) * (Real.sqrt (g A h) * Real.sqrt (n - g A h)) :=
        by gcongr
      _ = _ := by linear_combination -Real.sq_sqrt gn - c ^ 2 * Real.sq_sqrt nn

private lemma rescale {n : ℕ} (hn : 2 ≤ n) (f g : ℝ)
    (h : Real.sqrt f ≤ Real.sqrt g + Real.sqrt (((n : ℝ) - 1) * (n - g))) :
    Real.sqrt (((n : ℝ) + f) / D n - 1 / (n + 1 : ℝ)) ≤
      Real.sqrt (((n : ℝ) + g) / D n - 1 / (n + 1 : ℝ)) +
        Real.sqrt (((n : ℝ) - 1) * (2 / (n + 1 : ℝ) - ((n : ℝ) + g) / D n)) := by
  have nz : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have nd : 0 < D n := by unfold D; positivity
  have e (v : ℝ) : ((n : ℝ) + v) / D n - 1 / (n + 1 : ℝ) = v / D n := by
    unfold D
    field_simp; ring
  have q :
    ((n : ℝ) - 1) * (2 / (n + 1 : ℝ) - ((n : ℝ) + g) / D n) =
      (((n : ℝ) - 1) * (n - g)) / D n :=
    by unfold D; field_simp; ring
  rw [e, e, q, Real.sqrt_div' _ nd.le, Real.sqrt_div' _ nd.le, Real.sqrt_div' _ nd.le,
    ← add_div]
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

/-- **Fidelity balance.** For any finite pure-state ensemble with the projective two-design
moment in dimension $d\ge2$, apply a trace-preserving finite Kraus instrument and choose any
normalized guesses for its outcomes. Its mean output fidelity $F$ and mean estimation fidelity
$G$ satisfy $\sqrt{F-1/(d+1)}\le\sqrt{G-1/(d+1)}+\sqrt{(d-1)(2/(d+1)-G)}$.

Source: K. Banaszek, *Fidelity balance in quantum operations*, Phys. Rev. Lett. 86 (2001), 1366,
[DOI](https://doi.org/10.1103/PhysRevLett.86.1366), read in
[arXiv:quant-ph/0003123v2](https://arxiv.org/pdf/quant-ph/0003123v2#page=3),
(1), p. 1, and (16)–(25), p. 3.
The weighted two-design result for arbitrary, not necessarily optimal, guesses is derived here. -/
theorem fidelity_balance {n : ℕ} {s r : Type*} [Fintype s] [Fintype r] (hn : 2 ≤ n)
    (p : ProbDistribution s) (x : s → Ket (Fin n)) (hd : HasSwapMoment p x)
    (A : r → Matrix (Fin n) (Fin n) ℂ)
    (ht : ∑ j, (A j)ᴴ * A j = 1) (h : r → Ket (Fin n)) :
    Real.sqrt (outputMean p x A - 1 / (n + 1 : ℝ)) ≤
      Real.sqrt (estimateMean p x A h - 1 / (n + 1 : ℝ)) +
        Real.sqrt (((n : ℝ) - 1) * (2 / (n + 1 : ℝ) - estimateMean p x A h)) :=
  by rw [ff p x hd A ht, gg p x hd A ht]; apply rescale hn; exact (global hn A ht h).2.2

private lemma topguess {n : ℕ} (hn : 2 ≤ n) (B : M n) :
    ∃ v : Ket (Fin n),
      ∃ l : ℝ,
        (Bᴴ * B) *ᵥ v.vec = l • v.vec ∧
          v2 (B *ᵥ v.vec) = l ∧
            (∀ u : Ket (Fin n), v2 (B *ᵥ u.vec) ≤ l) ∧ hs2 B ≤ n * l := by
  have H : (Bᴴ * B).IsHermitian := by
    change (Bᴴ * B)ᴴ = Bᴴ * B
    simp [Matrix.conjTranspose_mul]
  have cn : 0 < Fintype.card (Fin n) := by simp; omega
  have ne : univ.Nonempty (α := Fin n) :=
    univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp cn)
  obtain ⟨k, hk, ek⟩ := Finset.exists_mem_eq_sup' ne H.eigenvalues
  let v : Ket (Fin n) :=
    ⟨H.eigenvectorBasis k, by
      rw [← EuclideanSpace.norm_sq_eq, H.eigenvectorBasis.orthonormal.1 k]; norm_num⟩
  refine ⟨v, H.eigenvalues k, H.mulVec_eigenvectorBasis k, ?_, ?_, ?_⟩
  · rw [H.eigenvalues_eq]; change _ = (ip (Bᴴ * B) v).re
    rw [← ev, ipE, Complex.ofReal_re]
  · intro u; have h := IsHermitian.inner_le_sup_eigenvalue_mul_inner (Bᴴ * B) H cn u.vec
    change (ip (Bᴴ * B) u).re ≤ _ * _ at h
    rw [← ev, ipE, ← v2cast, Complex.ofReal_re, Complex.ofReal_re,
      show v2 u.vec = 1 from u.normalized, mul_one, ek] at h
    exact h
  · have e := congrArg Complex.re (H.trace_eq_sum_eigenvalues)
    rw [← hstr, Complex.ofReal_re, Complex.re_sum] at e; rw [e]
    calc
      _ ≤ ∑ _j : Fin n, H.eigenvalues k :=
        sum_le_sum fun j _ ↦ ek ▸ Finset.le_sup' H.eigenvalues (mem_univ j)
      _ = _ := by simp

/-- **Optimal guesses for a fixed instrument.** In dimension $d\ge2$, fix a finite
weighted pure-state two-design and a finite Kraus family with $\sum_r A_r^*A_r=I$. There are
normalized guesses $h_r$ with $A_r^*A_r h_r=\lambda_r h_r$ such that $\lambda_r$ is the
largest squared output norm of $A_r$ on unit inputs. Their mean estimation fidelity is
$(d+\sum_r\lambda_r)/(d(d+1))$, at least $1/d$ and at most $2/(d+1)$. No other guesses for
that same instrument give a larger mean estimation fidelity.

Source: K. Banaszek, *Fidelity balance in quantum operations*, Phys. Rev. Lett. 86 (2001), 1366,
[DOI](https://doi.org/10.1103/PhysRevLett.86.1366), read in
[arXiv:quant-ph/0003123v2](https://arxiv.org/pdf/quant-ph/0003123v2#page=2),
(9)–(15), p. 2, and (18)–(19), p. 3.
The finite weighted two-design formulation is proved here. -/
theorem optimal_guesses {n : ℕ} {s r : Type*} [Fintype s] [Fintype r] (hn : 2 ≤ n)
    (p : ProbDistribution s) (x : s → Ket (Fin n)) (hd : HasSwapMoment p x)
    (A : r → Matrix (Fin n) (Fin n) ℂ)
    (ht : ∑ j, (A j)ᴴ * A j = 1) :
    ∃ h : r → Ket (Fin n),
      ∃ l : r → ℝ,
        (∀ j,
            ((A j)ᴴ * A j) *ᵥ (h j).vec = l j • (h j).vec ∧
              l j = ∑ k, Complex.normSq ((A j *ᵥ (h j).vec) k) ∧
                ∀ u : Ket (Fin n), (∑ k, Complex.normSq ((A j *ᵥ u.vec) k)) ≤ l j) ∧
          estimateMean p x A h = (n + ∑ j, l j) / ((n : ℝ) * (n + 1)) ∧
            (∀ y, estimateMean p x A y ≤ estimateMean p x A h) ∧
              1 / n ≤ estimateMean p x A h ∧ estimateMean p x A h ≤ 2 / (n + 1 : ℝ) := by
  choose h l hv he hb hc using fun j ↦ topguess hn (A j)
  have ng : g A h = ∑ j, l j := sum_congr rfl fun j _ ↦ he j
  have npos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have dpos : 0 < D n := by unfold D; positivity
  have eb := sum_le_sum (s := univ) fun j _ ↦ hc j
  rw [complete A ht, ← Finset.mul_sum, ← ng] at eb
  have low : 1 ≤ g A h := by nlinarith
  have hi : g A h ≤ n := (global hn A ht h).2.1
  refine
    ⟨h, l, fun j ↦ ⟨hv j, (he j).symm, hb j⟩, by rw [gg p x hd A ht, ng]; rfl, ?_, ?_, ?_⟩
  · intro y; rw [gg p x hd A ht, gg p x hd A ht]
    apply div_le_div_of_nonneg_right _ dpos.le; apply add_le_add_right; rw [ng]
    exact sum_le_sum fun j _ ↦ hb j (y j)
  · rw [gg p x hd A ht]; apply (div_le_div_iff₀ npos dpos).mpr; unfold D; nlinarith
  · rw [gg p x hd A ht]; apply (div_le_div_iff₀ dpos (by positivity)).mpr; unfold D
    nlinarith

/-! ## C. Diagonal instruments attaining the boundary -/

/-- **Boundary instrument.** In dimension $d\ge2$ choose $1/d\le t\le1$. The outcome
operator for basis label $r$ is diagonal, with entry $\sqrt t$ on that label and
$\sqrt{(1-t)/(d-1)}$ on every other label. The endpoint $t=1/d$ preserves the input, whereas
$t=1$ measures the computational basis. The associated guess is $|r\rangle$.

Source: K. Banaszek, *Fidelity balance in quantum operations*, Phys. Rev. Lett. 86 (2001), 1366,
[DOI](https://doi.org/10.1103/PhysRevLett.86.1366), read in
[arXiv:quant-ph/0003123v2](https://arxiv.org/pdf/quant-ph/0003123v2#page=3), (23)–(26), p. 3.
This parameter is $t=g/d$ in the notation of (26). -/
def diagonalInstrument (n : ℕ) (t : ℝ) (r : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun k ↦
    if k = r then (Real.sqrt t : ℂ) else (Real.sqrt ((1 - t) / ((n : ℝ) - 1)) : ℂ)

private lemma sumone {n : ℕ} {R : Type*} [AddCommMonoid R] (i : Fin n) (a b : R) :
    (∑ j, if j = i then a else b) = (n - 1) • b + a := by
  rw [← Finset.sum_erase_add _ _ (mem_univ i)]; simp only [ite_true]; congr 1
  calc
    _ = ∑ _j ∈ univ.erase i, b :=
      sum_congr rfl fun j hj ↦ ite_eq_right (mem_erase.mp hj).1
    _ = _ := by simp

private lemma ab {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 1 / n ≤ t) (h1 : t ≤ 1) :
    let a := Real.sqrt t
    let b := Real.sqrt ((1 - t) / ((n : ℝ) - 1))
    0 ≤ t ∧
      a ^ 2 = t ∧
        b ^ 2 = (1 - t) / (n - 1 : ℝ) ∧
          b ≤ a ∧
            (n - 1 : ℝ) * b ^ 2 + t = 1 ∧
              (n - 1 : ℝ) * b = Real.sqrt ((n - 1 : ℝ) * (1 - t)) := by
  have nd : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have np : 0 < (n : ℝ) := by linarith
  have tn : 0 ≤ t := le_trans (by positivity) ht
  have bp : 0 ≤ (1 - t) / (n - 1 : ℝ) := div_nonneg (by linarith) (by linarith)
  dsimp only
  refine ⟨tn, Real.sq_sqrt tn, Real.sq_sqrt bp, Real.sqrt_le_sqrt ?_, ?_, ?_⟩
  · apply (div_le_iff₀ (by linarith)).mpr
    have hh : 1 ≤ t * n := (div_le_iff₀ np).mp ht; linarith
  · rw [Real.sq_sqrt bp]; field_simp; ring
  · apply
      (sq_eq_sq₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt bp,
      Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]
    field_simp

private lemma diagComplete {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 1 / n ≤ t) (h1 : t ≤ 1) :
    ∑ r, (diagonalInstrument n t r)ᴴ * diagonalInstrument n t r = 1 := by
  obtain ⟨_, ha, _, _, hc, _⟩ := ab hn ht h1
  ext i j; by_cases e : i = j
  · subst j; rw [Matrix.sum_apply, Matrix.one_apply_eq]
    let b := Real.sqrt ((1 - t) / (n - 1 : ℝ)); let a := Real.sqrt t
    calc
      _ = ∑ r : Fin n, if r = i then ((a ^ 2 : ℝ) : ℂ) else ((b ^ 2 : ℝ) : ℂ) := by
        apply sum_congr rfl; intro r _
        rw [diagonalInstrument, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply_eq]
        by_cases h : r = i
        · subst r; simp [a, pow_two]
        · simp [h, Ne.symm h, b, pow_two]
      _ = 1 := by
        rw [sumone]
        exact_mod_cast
          (by
            rw [nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), ha]
            simpa only [Nat.cast_one] using hc :
            (n - 1) • b ^ 2 + a ^ 2 = 1)
  · simp [diagonalInstrument, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.sum_apply, e]

private lemma diagtr {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 1 / n ≤ t) (h1 : t ≤ 1)
    (r : Fin n) :
    (diagonalInstrument n t r).trace =
      ((Real.sqrt t + Real.sqrt ((n - 1 : ℝ) * (1 - t)) : ℝ) : ℂ) :=
  by
  obtain ⟨_, _, _, _, _, hb⟩ := ab hn ht h1
  rw [diagonalInstrument, Matrix.trace_diagonal, sumone, ← hb]; push_cast
  rw [nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring

private lemma atGuess {n : ℕ} {t : ℝ} (tn : 0 ≤ t) (r : Fin n) :
    v2 (diagonalInstrument n t r *ᵥ (Ket.basis r).vec) = t := by
  unfold v2; rw [sum_eq_single r]
  · simp [diagonalInstrument, Matrix.mulVec_diagonal, Ket.basis, Complex.normSq_ofReal, ← sq, tn]
  · intro k _ h; simp [diagonalInstrument, Matrix.mulVec_diagonal, Ket.basis, h, Ne.symm h]
  · simp

private lemma best {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 1 / n ≤ t) (h1 : t ≤ 1)
    (r : Fin n) (x : Ket (Fin n)) : v2 (diagonalInstrument n t r *ᵥ x.vec) ≤ t := by
  obtain ⟨tn, ha, hb, hle, _, _⟩ := ab hn ht h1
  have le (k : Fin n) :
    Complex.normSq
        (if k = r then (Real.sqrt t : ℂ) else (Real.sqrt ((1 - t) / (n - 1 : ℝ)) : ℂ)) ≤
      t := by
    split <;> simp [Complex.normSq_ofReal, ← sq] <;>
      nlinarith [Real.sqrt_nonneg ((1 - t) / (n - 1 : ℝ)), Real.sqrt_nonneg t]
  calc
    _ ≤ ∑ k, t * Complex.normSq (x k) := by
      apply sum_le_sum; intro k _
      change Complex.normSq ((diagonalInstrument n t r *ᵥ x.vec) k) ≤ _
      rw [diagonalInstrument, Matrix.mulVec_diagonal, Complex.normSq_mul]
      exact mul_le_mul_of_nonneg_right (le k) (Complex.normSq_nonneg _)
    _ = t := by rw [← Finset.mul_sum, x.normalized, mul_one]

/-- **Fidelities of the diagonal instrument.** With a finite weighted pure-state two-design
in dimension $d\ge2$ and $1/d\le t\le1$, the diagonal outcome operators obey Kraus completeness.
The basis guesses are optimal and give $G=(1+t)/(d+1)$. The mean output fidelity is
$F=(1+(\sqrt t+\sqrt{(d-1)(1-t)})^2)/(d+1)$.

Source: K. Banaszek, *Fidelity balance in quantum operations*, Phys. Rev. Lett. 86 (2001), 1366,
[DOI](https://doi.org/10.1103/PhysRevLett.86.1366), read in
[arXiv:quant-ph/0003123v2](https://arxiv.org/pdf/quant-ph/0003123v2#page=3), (23)–(26), p. 3.
These finite-ensemble formulas are derived here. -/
theorem diagonal_frontier {n : ℕ} {s : Type*} [Fintype s] (hn : 2 ≤ n)
    (p : ProbDistribution s) (x : s → Ket (Fin n)) (hd : HasSwapMoment p x) {t : ℝ}
    (ht : 1 / n ≤ t) (h1 : t ≤ 1) :
    let A := diagonalInstrument n t
    (∑ r, (A r)ᴴ * A r = 1) ∧
      estimateMean p x A Ket.basis = (1 + t) / (n + 1 : ℝ) ∧
        outputMean p x A =
            (1 + (Real.sqrt t + Real.sqrt ((n - 1 : ℝ) * (1 - t))) ^ 2) / (n + 1 : ℝ) ∧
          ∀ y : Fin n → Ket (Fin n), estimateMean p x A y ≤ estimateMean p x A Ket.basis := by
  have complete := diagComplete hn ht h1; have tn : 0 ≤ t := (ab hn ht h1).1
  have nf :
    (f (diagonalInstrument n t)) = n * (Real.sqrt t + Real.sqrt ((n - 1 : ℝ) * (1 - t))) ^ 2 := by
    unfold f; simp_rw [diagtr hn ht h1, Complex.normSq_ofReal]; simp [pow_two]
  have ng : (g (diagonalInstrument n t) Ket.basis) = n * t := by simp [g, atGuess tn]
  have pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  dsimp only; refine ⟨complete, ?_, ?_, ?_⟩
  · rw [gg p x hd _ complete, ng]; unfold D; field_simp
  · rw [ff p x hd _ complete, nf]; unfold D; field_simp
  · intro y; rw [gg p x hd _ complete, gg p x hd _ complete]
    apply div_le_div_of_nonneg_right _ (by unfold D; positivity)
    apply add_le_add_right; unfold g; apply sum_le_sum; intro k _; rw [atGuess tn]
    exact best hn ht h1 k _

/-- **Attainment of every point on the upper boundary.** For any finite weighted pure-state
two-design in dimension $d\ge2$, prescribe an optimal estimation fidelity
$1/d\le\gamma\le2/(d+1)$. The diagonal instrument with $t=(d+1)\gamma-1$ is trace preserving,
has optimal basis-guess fidelity $G=\gamma$, and reaches equality in the square-root bound
on output fidelity.

Source: K. Banaszek, *Fidelity balance in quantum operations*, Phys. Rev. Lett. 86 (2001), 1366,
[DOI](https://doi.org/10.1103/PhysRevLett.86.1366), read in
[arXiv:quant-ph/0003123v2](https://arxiv.org/pdf/quant-ph/0003123v2#page=3), (23)–(26), p. 3.
Attainment for finite ensembles with this moment is proved here. -/
theorem attains_target {n : ℕ} {s : Type*} [Fintype s] (hn : 2 ≤ n)
    (p : ProbDistribution s) (x : s → Ket (Fin n)) (hd : HasSwapMoment p x) (γ : ℝ)
    (hγ : 1 / n ≤ γ) (hu : γ ≤ 2 / (n + 1 : ℝ)) :
    let t := ((n : ℝ) + 1) * γ - 1
    let A := diagonalInstrument n t
    (∑ r, (A r)ᴴ * A r = 1) ∧
      estimateMean p x A Ket.basis = γ ∧
        (∀ y : Fin n → Ket (Fin n), estimateMean p x A y ≤ γ) ∧
          Real.sqrt (outputMean p x A - 1 / (n + 1 : ℝ)) =
            Real.sqrt (γ - 1 / (n + 1 : ℝ)) +
              Real.sqrt (((n : ℝ) - 1) * (2 / (n + 1 : ℝ) - γ)) := by
  let t := ((n : ℝ) + 1) * γ - 1
  have nd : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have pos : 0 < (n : ℝ) + 1 := by linarith
  have ht : 1 / (n : ℝ) ≤ t := by
    unfold t
    have q : 1 ≤ γ * (n : ℝ) := (div_le_iff₀ (by linarith)).mp hγ; linarith
  have hu' : t ≤ 1 := by
    unfold t
    have q : γ * ((n : ℝ) + 1) ≤ 2 := (le_div_iff₀ pos).mp hu; linarith
  obtain ⟨hc, hg, hf, hopt⟩ := diagonal_frontier hn p x hd ht hu'; dsimp only at hc hg hf hopt ⊢
  change _ ∧ estimateMean p x (diagonalInstrument n t) Ket.basis = γ ∧ _ ∧ _
  have te : (1 + t) / (n + 1 : ℝ) = γ := by unfold t; field_simp; ring
  rw [te] at hg; refine ⟨hc, hg, fun y ↦ (hopt y).trans hg.le, ?_⟩
  change Real.sqrt (outputMean p x (diagonalInstrument n t) - _) = _; rw [hf, ← te]
  have z (v : ℝ) : (1 + v) / (n + 1 : ℝ) - 1 / (n + 1 : ℝ) = v / (n + 1 : ℝ) := by ring
  have z' :
    ((n : ℝ) - 1) * (2 / (n + 1 : ℝ) - (1 + t) / (n + 1 : ℝ)) =
      (((n : ℝ) - 1) * (1 - t)) / (n + 1 : ℝ) :=
    by ring
  rw [z, z, z', Real.sqrt_div' _ pos.le, Real.sqrt_div' _ pos.le,
    Real.sqrt_div' _ pos.le,
    Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), add_div]

end FidelityBalance
