/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.ChannelRepresentations
public import QuantumInfo.Entropy.VonNeumann
public import QuantumInfo.States.Ensemble

/-!
# Generalized amplitude damping

The memoryless qubit channel and its unassisted classical coding model.

## i. Overview

Generalized amplitude damping has a damping parameter $\gamma$ and an excitation parameter $\nu$,
both in $[0,1]$. The block channel acts on the computational basis `Fin n → Fin 2` by the Kraus
sum over all ordered tensor products of the four one-qubit operators. Ensembles and codes may
use arbitrary mixed block states, including states entangled among uses. Decoding is by one POVM
on the entire output block, with no shared entanglement or feedback.

## ii. Key results

- `kraus_complete` and `tensorKraus_complete`: single-use and block Kraus completeness.
- `channel_map`: the bundled block channel acts by the explicit tensor Kraus sum.
- `holevo` and `capacity`: the finite-block Holevo supremum in bits and the operational
  unassisted classical capacity, respectively.

## iii. Table of contents

- A. Kraus operators and the block channel
- B. Finite ensembles and the Holevo quantity
- C. Codes and operational capacity

## iv. References

[OpenAI comparator specification, lines 13–84](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/AmplitudeDamping.lean#L13-L84).
Lines 13–42 specify the basis, entropy, states and channel; lines 44–59 specify the ensemble
supremum; lines 61–84 specify the finite codes, rate condition and capacity.
-/

@[expose] public section

namespace PhyslibExt.QuantumInfo.GeneralizedAmplitudeDamping

open Filter Matrix
open scoped Matrix Topology

noncomputable section

/-! ## A. Kraus operators and the block channel -/

/-- The damping probability `γ` and excitation parameter `ν`, each in the closed unit interval. -/
structure Parameters where
  γ : ℝ
  ν : ℝ
  gamma_mem : γ ∈ Set.Icc 0 1
  nu_mem : ν ∈ Set.Icc 0 1

/-- Computational-basis words of a block of `n` qubits, indexed by site. -/
abbrev Basis (n : ℕ) := Fin n → Fin 2

namespace Parameters

/-- For damping and excitation parameters $\gamma,\nu\in[0,1]$, the Kraus operators
$K_0,K_1,K_2,K_3$ in order are
$$
\sqrt{1-\nu}\,\operatorname{diag}(1,\sqrt{1-\gamma}),\qquad
\sqrt{\gamma(1-\nu)}\,|0\rangle\langle1|,\qquad
\sqrt{\nu}\,\operatorname{diag}(\sqrt{1-\gamma},1),\qquad
\sqrt{\gamma\nu}\,|1\rangle\langle0|.
$$
Rows index the output and columns index the input, both in the computational basis
$(|0\rangle,|1\rangle)$. -/
def kraus (p : Parameters) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![Real.sqrt (1 - p.ν), 0;
       0, (Real.sqrt (1 - p.ν) * Real.sqrt (1 - p.γ) : ℝ)],
    !![0, Real.sqrt (p.γ * (1 - p.ν)); 0, 0],
    !![(Real.sqrt p.ν * Real.sqrt (1 - p.γ) : ℝ), 0; 0, Real.sqrt p.ν],
    !![0, 0; Real.sqrt (p.γ * p.ν), 0]]

/-- The adjoint-products of the four one-qubit Kraus operators sum to the identity. -/
lemma kraus_complete (p : Parameters) : ∑ r, (p.kraus r)ᴴ * p.kraus r = 1 := by
  have hγ : 0 ≤ 1 - p.γ := sub_nonneg.mpr p.gamma_mem.2
  have hν : 0 ≤ 1 - p.ν := sub_nonneg.mpr p.nu_mem.2
  have hs (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x * Real.sqrt x = x :=
    Real.mul_self_sqrt hx
  have hs_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (Real.sqrt x * Real.sqrt y) * (Real.sqrt x * Real.sqrt y) = x * y := by
    rw [mul_mul_mul_comm, hs x hx, hs y hy]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [kraus, Fin.sum_univ_four, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Complex.star_def, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      hs_mul _ _ hν hγ, hs_mul _ _ p.nu_mem.1 hγ, hs _ hν, hs _ p.nu_mem.1,
      hs _ (mul_nonneg p.gamma_mem.1 hν), hs _ (mul_nonneg p.gamma_mem.1 p.nu_mem.1)] <;>
    push_cast <;> ring

/-- The block Kraus operator indexed by one Kraus choice per site. Its entry at output word `i`
 and input word `j` is the product of the corresponding single-site entries. -/
def tensorKraus (p : Parameters) {n : ℕ} (r : Fin n → Fin 4) : Matrix (Basis n) (Basis n) ℂ :=
  Matrix.of fun i j ↦ ∏ k, p.kraus (r k) (i k) (j k)

/-- Let $T_r$ be the ordered tensor Kraus operator for the choices
$r:\operatorname{Fin}(n)\to\operatorname{Fin}(4)$ of the generalized amplitude-damping channel.
The adjoint-products satisfy $\sum_r T_r^\dagger T_r=I$ on the block basis
$\operatorname{Fin}(n)\to\operatorname{Fin}(2)$, including the empty block. -/
lemma tensorKraus_complete (p : Parameters) (n : ℕ) :
    ∑ r : Fin n → Fin 4, (p.tensorKraus r)ᴴ * p.tensorKraus r = 1 := by
  ext i j
  let f (k : Fin n) (r : Fin 4) (a : Fin 2) := star (p.kraus r a (i k)) * p.kraus r a (j k)
  have h (k : Fin n) : (∑ r, ∑ a, f k r a) = (1 : Matrix (Fin 2) (Fin 2) ℂ) (i k) (j k) := by
    simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M (i k) (j k)) p.kraus_complete
  calc
    _ = ∑ r : Fin n → Fin 4, ∑ a : Basis n, ∏ k, f k (r k) (a k) := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, tensorKraus,
        Matrix.of_apply, star_prod, Finset.prod_mul_distrib, f]
    _ = ∑ r : Fin n → Fin 4, ∏ k, ∑ a, f k (r k) a :=
      Finset.sum_congr rfl fun r _ ↦ (Fintype.prod_sum fun k a ↦ f k (r k) a).symm
    _ = ∏ k, ∑ r, ∑ a, f k r a := (Fintype.prod_sum fun k r ↦ ∑ a, f k r a).symm
    _ = _ := by
      simp only [h]
      by_cases hij : i = j
      · subst j
        simp
      · obtain ⟨k, hk⟩ : ∃ k, i k ≠ j k := by
          by_contra! heq
          exact hij (funext heq)
        rw [Matrix.one_apply_ne hij]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

/-- For the one-qubit generalized amplitude-damping Kraus matrices $K_0,\ldots,K_3$
with $\gamma,\nu\in[0,1]$, the memoryless channel on $n$ qubits is
$$
\Phi_n(A)=\sum_{r:\operatorname{Fin}(n)\to\operatorname{Fin}(4)} T_r A T_r^\dagger,
\qquad T_r(i,j)=\prod_{k\in\operatorname{Fin}(n)} K_{r(k)}(i(k),j(k)).
$$
Here $A$ is a block matrix, $i,j:\operatorname{Fin}(n)\to\operatorname{Fin}(2)$ are output and
input basis words, and $T_r^\dagger$ is the adjoint of $T_r$. For $n=0$ there is one empty word
and one empty Kraus choice; the empty product is $1$, so $\Phi_0$ is the identity on $1\times1$
matrices. -/
def channel (p : Parameters) (n : ℕ) : CPTPMap (Basis n) (Basis n) :=
  Channels.ofKraus p.tensorKraus (p.tensorKraus_complete n)

/-- On matrices the block channel is the sum of conjugations by its ordered tensor Kraus family. -/
lemma channel_map (p : Parameters) (n : ℕ) (A : Matrix (Basis n) (Basis n) ℂ) :
    (p.channel n).map A = ∑ r : Fin n → Fin 4, p.tensorKraus r * A * (p.tensorKraus r)ᴴ := by
  rw [channel, Channels.ofKraus_map]
  simp [MatrixMap.of_kraus]

/-! ## B. Finite ensembles and the Holevo quantity -/

/-- Applying the channel to each mixed signal while keeping its probability weight. -/
def outputEnsemble (p : Parameters) {n : ℕ} {α : Type*} [Fintype α]
    (e : MEnsemble (Basis n) α) : MEnsemble (Basis n) α :=
  ⟨fun a ↦ p.channel n (e.states a), e.distr⟩

/-- Holevo information in bits: the entropy of the mean output minus the mean output entropy,
 divided by `Real.log 2` to convert from nats. -/
def ensembleValue (p : Parameters) {n : ℕ} {α : Type*} [Fintype α]
    (e : MEnsemble (Basis n) α) : ℝ :=
  let out := p.outputEnsemble e
  (Sᵥₙ (Ensemble.mix out) - ∑ a, (e.distr a : ℝ) * Sᵥₙ (out.states a)) / Real.log 2

/-- Let $(w_a,\rho_a)_{a\in I}$ be a finite ensemble of $n$-qubit density matrices, with
$w_a\ge 0$ and $\sum_{a\in I}w_a=1$. For the $n$-use generalized amplitude-damping channel
$\Phi_n$ with parameters $\gamma,\nu\in[0,1]$, set $A_a=\Phi_n(\rho_a)$ and
$\bar A=\sum_{a\in I}w_a A_a$. The ensemble's Holevo information in bits is
$$
\frac{\operatorname{Re}\operatorname{Tr}f(\bar A)
-\sum_{a\in I}w_a\,\operatorname{Re}\operatorname{Tr}f(A_a)}{\log 2},
$$
where $f(t)=-t\log t$ for $t>0$, $f(0)=0$, and $f$ acts on each matrix by spectral
functional calculus. Here $\log$ is natural, $\operatorname{Tr}$ is the matrix trace, and
$\operatorname{Re}$ takes its real part. -/
lemma ensembleValue_eq (p : Parameters) {n : ℕ} {α : Type*} [Fintype α]
    (e : MEnsemble (Basis n) α) :
    p.ensembleValue e =
      ((cfc Real.negMulLog
          (∑ a, ((e.distr a : ℝ) : ℂ) • (p.channel n).map (e.states a).m)).trace.re -
        ∑ a, (e.distr a : ℝ) *
          (cfc Real.negMulLog ((p.channel n).map (e.states a).m)).trace.re) / Real.log 2 := by
  have entropy_eq (ρ : MState (Basis n)) :
      Sᵥₙ ρ = (cfc Real.negMulLog ρ.m).trace.re := by
    rw [Sᵥₙ_eq_trace_cfc_negMulLog, HermitianMat.trace_eq_re_trace, HermitianMat.mat_cfc,
      MState.mat_M]
    rfl
  simp only [ensembleValue, entropy_eq, Ensemble.mix_of, outputEnsemble, MEnsemble.states,
    CPTPMap.mat_coe_eq_apply_mat]
  rfl

/-- The `n`-use Holevo quantity in bits, taking the real supremum over all finite ensembles
 of arbitrary mixed inputs. The normalized weights preclude an empty ensemble. -/
def holevo (p : Parameters) (n : ℕ) : ℝ :=
  sSup (Set.range fun e : Σ m : ℕ, MEnsemble (Basis n) (Fin m) ↦ p.ensembleValue e.2)

end Parameters

/-! ## C. Codes and operational capacity -/

/-- An unassisted classical code for a block of `n` qubits: a positive number of messages,
 an arbitrary mixed input state per message, and one normalized collective decoding POVM. -/
structure Code (n : ℕ) where
  messages : ℕ
  messages_pos : 0 < messages
  encoding : Fin messages → MState (Basis n)
  decoding : POVM (Fin messages) (Basis n)

/-- A length-$n$ code with $M>0$ messages has rate $\log_2(M)/n$ bits per use for $n>0$.
At $n=0$ the rate is zero by the real-division convention. -/
def Code.rate {n : ℕ} (c : Code n) : ℝ :=
  Real.log (c.messages : ℝ) / Real.log 2 / (n : ℝ)

namespace Parameters

/-- Uniform-message error: one minus the mean Born probability of decoding the sent message. -/
def averageError (p : Parameters) {n : ℕ} (c : Code n) : ℝ :=
  1 - (∑ a, (c.decoding.measure (p.channel n (c.encoding a)) a : ℝ)) / (c.messages : ℝ)

/-- For a length-$n$ code with $M>0$ equiprobable messages, let $\rho_a$ be the density matrix
encoding message $a\in\operatorname{Fin}(M)$ and let $(D_a)_a$ be the collective decoding POVM:
$D_a\succeq 0$ and $\sum_a D_a=I$. With $\Phi_n$ the $n$-use generalized amplitude-damping
channel at parameters $\gamma,\nu\in[0,1]$, the average decoding error is
$$
1-\frac{1}{M}\sum_{a\in\operatorname{Fin}(M)}
  \operatorname{Re}\operatorname{Tr}(D_a\,\Phi_n(\rho_a)).
$$
Here $\operatorname{Re}\operatorname{Tr}$ is the real part of the matrix trace; each summand
is the Born probability of decoding $a$ when $a$ was sent. -/
lemma averageError_eq (p : Parameters) {n : ℕ} (c : Code n) :
    p.averageError c = 1 -
      (∑ a, ((c.decoding.mats a).mat * (p.channel n).map (c.encoding a).m).trace.re) /
        (c.messages : ℝ) := by
  simp only [averageError, POVM.measure, ProbDistribution.mk', ProbDistribution.funlike_apply,
    HermitianMat.inner_eq_re_trace]
  rfl

/-- A rate is achievable if there is one code per block length, with error tending to zero and
 rate at least `R - ε` eventually for every `ε > 0`. -/
def Achievable (p : Parameters) (R : ℝ) : Prop :=
  ∃ c : (n : ℕ) → Code n,
    Tendsto (fun n ↦ p.averageError (c n)) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, R - ε ≤ (c n).rate

/-- The operational unassisted classical capacity in bits per use, defined as the real supremum
 of all achievable rates. -/
def capacity (p : Parameters) : ℝ := sSup { R | p.Achievable R }

end Parameters

end

end PhyslibExt.QuantumInfo.GeneralizedAmplitudeDamping
