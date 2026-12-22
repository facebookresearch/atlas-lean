/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Advantage
public import CSLibExt.Crypto.PublicKey.Assumptions.LWE
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Nat.Log

/-!
# The Blum–Kalai–Wasserman algorithm for learning parity with noise

For every constant noise rate below one half, parities under the uniform distribution with
random classification noise are learnable with subexponentially many examples and time.
-/

@[expose] public section

namespace WantedExt.ComputerScience.BlumKalaiWassermanWanted

open Cslib.Crypto.Framework (winProb)
open Cslib.Crypto.PublicKey.Assumptions (lweErrors)
open Cslib.Probability.PMF (uniformOfFintype)
open scoped Matrix NNReal ENNReal

/-- **Blum–Kalai–Wasserman input encoding.** For sample- and coin-count functions $m$ and $r$,
the code of an input $(k, A, b, \omega)$ is the unary header $1^k 0$ for the length $k$,
followed by the $(m(k)) \cdot k$ entries of $A$ row by row as bits ($1$ for $1$ and $0$ for
$0$), then the $m(k)$ bits of $b$, then the $r(k)$ coin bits of $\omega$. For fixed $m$ and $r$
the first $0$ bit determines $k$ and hence every block length, so the encoding is injective
and the input is recoverable from its code. -/
def bkwEncodeInput (m r : ℕ → ℕ)
    (x : Σ k, Matrix (Fin (m k)) (Fin k) (ZMod 2) × (Fin (m k) → ZMod 2) ×
      (Fin (r k) → Bool)) : List Bool :=
  List.replicate x.1 true ++ [false] ++
    ((List.finRange (m x.1)).flatMap fun i =>
      (List.finRange x.1).map fun j => decide (x.2.1 i j = 1)) ++
    ((List.finRange (m x.1)).map fun i => decide (x.2.2.1 i = 1)) ++
    ((List.finRange (r x.1)).map fun i => x.2.2.2 i)

/-- **Blum–Kalai–Wasserman output encoding.** The code of an output $(k, s)$ is the $k$ bits of
the vector $s$, one bit per coordinate ($1$ for $1$ and $0$ for $0$). -/
def bkwEncodeOutput (x : Σ k, Fin k → ZMod 2) : List Bool :=
  (List.finRange x.1).map fun i => decide (x.2 i = 1)

/-- **The Blum–Kalai–Wasserman algorithm for learning parity with noise.** Fix a constant noise
rate $0 \le \eta < 1/2$. In the length-$k$ parity problem, each example $(x, \ell)$ has $x$
uniform in $\{0,1\}^k$ and label $\ell = x \cdot c \bmod 2$ flipped independently with
probability $\eta$, for an unknown $c \in \{0,1\}^k$, and examples are independent. Then there
is an algorithm which, for every length $k$ and every unknown vector $c$, uses at most
$2^{\lfloor c_1 k/\lfloor\log_2(k+2)\rfloor\rfloor+2}$ examples for a constant $c_1$ depending
only on $\eta$, runs in total time at most
$2^{\lfloor c_2 k/\lfloor\log_2(k+2)\rfloor\rfloor+2}$ for a constant $c_2$ depending only on
$\eta$ (so both are $2^{O(k/\log k)}$), and outputs $c$ except with probability at most
$C e^{-\gamma k}$ for constants $C$ and $\gamma > 0$ depending only on $\eta$ (exponentially
small in $k$). The $+2$ in the exponents covers small lengths, where
$\lfloor\log_2(k+2)\rfloor = 1$. The algorithm is a family of solvers, one per length, each a
deterministic function of the examples and fresh random coins, computed by a single Turing
machine within the stated time on every input; inputs are encoded as the unary header $1^k 0$
followed by the example matrix row by row, the labels and the coins, and outputs as the bits
of the recovered vector. Success is measured on uniform examples with independent noise for
each fixed secret.

Source: A. Blum, A. Kalai and H. Wasserman, *Noise-tolerant learning, the parity problem, and
the statistical query model*, Journal of the ACM 50(4):506–519, 2003, Section 3.1, Theorem 2;
bounds from the preprint arXiv:cs/0010022v1. -/
theorem_wanted blumKalaiWasserman (η : ℝ≥0) (hη : η < 1 / 2)
    (χ : PMF (ZMod 2)) (hχ1 : χ 1 = (η : ℝ≥0∞)) (hχ0 : χ 0 = ((1 - η : ℝ≥0) : ℝ≥0∞)) :
    ∃ (m : ℕ → ℕ) (c₁ : ℕ),
      (∀ k, m k ≤ 2 ^ (c₁ * k / Nat.log 2 (k + 2) + 2)) ∧
      ∃ (r : ℕ → ℕ),
      ∃ (F : (k : ℕ) → Matrix (Fin (m k)) (Fin k) (ZMod 2) → (Fin (m k) → ZMod 2) →
          (Fin (r k) → Bool) → (Fin k → ZMod 2)),
      ∃ (T : ℕ → ℕ) (c₂ : ℕ),
        (∀ k, T k ≤ 2 ^ (c₂ * k / Nat.log 2 (k + 2) + 2)) ∧
        (∀ k, r k ≤ T k) ∧
        ∃ (C γ : ℝ), 0 < γ ∧
          (∀ k, ∀ s : Fin k → ZMod 2,
            1 - winProb
              ((uniformOfFintype
                (Matrix (Fin (m k)) (Fin k) (ZMod 2) × (Fin (r k) → Bool))).bind
                fun ω => (lweErrors χ (m k)).map
                  fun e => decide (F k ω.1 (ω.1 *ᵥ s + e) ω.2 = s)) ≤
              C * Real.exp (-γ * (k : ℝ))) ∧
        ∃ (h : Turing.TM2ComputableInTime (bkwEncodeInput m r) bkwEncodeOutput
            (fun x => ⟨x.1, F x.1 x.2.1 x.2.2.1 x.2.2.2⟩)),
          ∀ (k : ℕ) (A : Matrix (Fin (m k)) (Fin k) (ZMod 2)) (b : Fin (m k) → ZMod 2)
            (ω : Fin (r k) → Bool),
            h.time (bkwEncodeInput m r ⟨k, A, b, ω⟩).length ≤ T k

end WantedExt.ComputerScience.BlumKalaiWassermanWanted
