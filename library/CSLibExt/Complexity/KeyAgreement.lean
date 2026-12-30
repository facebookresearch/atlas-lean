/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Classes
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity

/-!
# Two-party key-agreement protocols against polynomial-size circuits

A two-party interactive key-agreement protocol on unary security parameter $1^n$ is modeled by
four uniform polynomial-time functions `(aMsg, bMsg, aOut, bOut)` and four polynomials
`(sA, sB, r, q)` bounding Alice's coins, Bob's coins, the number of alternating two-message
rounds, and the length of every message sent during execution.

In each round, Alice sends a message determined by $(1^n, r_A, \mathrm{tr})$ and Bob replies with
a message determined by $(1^n, r_B, \mathrm{tr} \mathbin{+\!+} [m_A])$. After $r(n)$ rounds the
parties output single bits $k_A$ and $k_B$. Correctness asks that $1 - \Pr[k_A = k_B]$ is
negligible in $n$. Security asks that for every family of encoded flat Boolean circuits $E_n$ of
polynomial gate count (the same circuit model used for `OWFExists` and `PKExists`), the excess
probability $\Pr[E_n(\mathrm{tr}) = k_A] - 1/2$ is negligible in $n$.

## References

* [R. Impagliazzo and S. Rudich, *Limits on the Provable Consequences of One-way Permutations*
  (§1, pp. 1–5, and §2, p. 5)][impagliazzo1995limits]
* [R. Impagliazzo, *A Personal View of Average-Case Complexity*
  (§2, p. 3, and §2.4–2.5, pp. 7–9)][impagliazzo1995average]
* [B. Barak and M. Mahmoody-Ghidary, *Merkle Puzzles are Optimal*
  (§1, Theorem 1.1, p. 2, and §3, p. 3)][barak2008merkle]
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.KeyAgreement

open Cslib.Complexity.Classes
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory

/-- **Transcript of a two-party interactive protocol.** Let $A_{\mathrm{msg}}$ and
$B_{\mathrm{msg}}$ be functions mapping a triple $(u, c, t)$ of a bitstring $u$, a coin bitstring
$c$, and a list $t$ of bitstrings to a bitstring. For a security parameter $n \in \mathbb{N}$,
coin strings $r_A$ and $r_B$, a remaining round count $k \in \mathbb{N}$, and an initial
transcript $t_0$, the transcript after $k$ alternating rounds is defined recursively on $k$:
when $k = 0$ it is $t_0$; when $k = m + 1$, let $u = 1^n$ be the list of $n$ true bits (empty when
$n = 0$), let $m_A = A_{\mathrm{msg}}(u, r_A, t_0)$, let
$m_B = B_{\mathrm{msg}}(u, r_B, t_0 \mathbin{+\!+} [m_A])$, and continue for $m$ rounds from
$t_0 \mathbin{+\!+} [m_A, m_B]$.

Thus starting from the empty list produces a list of $2k$ messages in chronological order, and each
party sees only $1^n$, its own coin string, and the messages exchanged before its move. This
recursive operational encoding of alternating message exchange is defined here and is not a named
definition of any cited source. -/
def transcript
    (aMsg bMsg : List Bool × List Bool × List (List Bool) → List Bool)
    (n : ℕ) (rA rB : List Bool) : ℕ → List (List Bool) → List (List Bool)
  | 0, tr => tr
  | k + 1, tr =>
    let u := List.replicate n true
    let mA := aMsg (u, rA, tr)
    let mB := bMsg (u, rB, tr ++ [mA])
    transcript aMsg bMsg n rA rB k (tr ++ [mA, mB])

@[simp]
theorem transcript_zero
    (aMsg bMsg : List Bool × List Bool × List (List Bool) → List Bool)
    (n : ℕ) (rA rB : List Bool) (tr : List (List Bool)) :
    transcript aMsg bMsg n rA rB 0 tr = tr :=
  rfl

theorem transcript_succ
    (aMsg bMsg : List Bool × List Bool × List (List Bool) → List Bool)
    (n : ℕ) (rA rB : List Bool) (k : ℕ) (tr : List (List Bool)) :
    transcript aMsg bMsg n rA rB (k + 1) tr =
      let u := List.replicate n true
      let mA := aMsg (u, rA, tr)
      let mB := bMsg (u, rB, tr ++ [mA])
      transcript aMsg bMsg n rA rB k (tr ++ [mA, mB]) :=
  rfl

@[simp]
theorem length_transcript
    (aMsg bMsg : List Bool × List Bool × List (List Bool) → List Bool)
    (n : ℕ) (rA rB : List Bool) (k : ℕ) (tr : List (List Bool)) :
    (transcript aMsg bMsg n rA rB k tr).length = tr.length + 2 * k := by
  induction k generalizing tr with
  | zero => simp [transcript]
  | succ k ih =>
    simp only [transcript, ih, List.length_append, List.length_cons, List.length_nil]
    omega

/-- **Key-agreement probability.** Given next-message maps $A_{\mathrm{msg}}, B_{\mathrm{msg}}$,
output-bit maps $A_{\mathrm{out}}, B_{\mathrm{out}}$, polynomials $s_A, s_B, r$ with
natural-number coefficients, and a security parameter $n \in \mathbb{N}$, the agreement probability
at parameter $n$ is the rational fraction

$$
\frac{N}{2^{s_A(n) + s_B(n)}},
$$

where $N$ is the number of pairs $(r_A, r_B) \in \{0,1\}^{s_A(n)} \times \{0,1\}^{s_B(n)}$ for
which $A_{\mathrm{out}}(1^n, r_A, T) = B_{\mathrm{out}}(1^n, r_B, T)$, with $T$ the $r(n)$-round
protocol transcript generated from $n$, $r_A$, $r_B$, and the empty initial transcript.

When $s_A(n) = 0$ or $s_B(n) = 0$, the corresponding coin space has a single empty string, so the
denominator $2^{s_A(n) + s_B(n)}$ is always positive; when $r(n) = 0$, the transcript $T$ is empty.
This probability functional is defined here and is not a named definition of any cited source. -/
noncomputable def agreeProb
    (aMsg bMsg : List Bool × List Bool × List (List Bool) → List Bool)
    (aOut bOut : List Bool × List Bool × List (List Bool) → Bool)
    (sA sB r : Polynomial ℕ) (n : ℕ) : ℚ :=
  (Set.ncard
      {p : (Fin (sA.eval n) → Bool) × (Fin (sB.eval n) → Bool) |
        let u := List.replicate n true
        let rA := List.ofFn p.1
        let rB := List.ofFn p.2
        let tr := transcript aMsg bMsg n rA rB (r.eval n) []
        aOut (u, rA, tr) = bOut (u, rB, tr)} : ℚ) /
    (2 : ℚ) ^ (sA.eval n + sB.eval n)

theorem agreeProb_nonneg
    (aMsg bMsg : List Bool × List Bool × List (List Bool) → List Bool)
    (aOut bOut : List Bool × List Bool × List (List Bool) → Bool)
    (sA sB r : Polynomial ℕ) (n : ℕ) :
    0 ≤ agreeProb aMsg bMsg aOut bOut sA sB r n := by
  unfold agreeProb
  positivity

theorem agreeProb_le_one
    (aMsg bMsg : List Bool × List Bool × List (List Bool) → List Bool)
    (aOut bOut : List Bool × List Bool × List (List Bool) → Bool)
    (sA sB r : Polynomial ℕ) (n : ℕ) :
    agreeProb aMsg bMsg aOut bOut sA sB r n ≤ 1 := by
  unfold agreeProb
  rw [div_le_one (by positivity)]
  have hle : Set.ncard
      {p : (Fin (sA.eval n) → Bool) × (Fin (sB.eval n) → Bool) |
        let u := List.replicate n true
        let rA := List.ofFn p.1
        let rB := List.ofFn p.2
        let tr := transcript aMsg bMsg n rA rB (r.eval n) []
        aOut (u, rA, tr) = bOut (u, rB, tr)} ≤
      2 ^ (sA.eval n + sB.eval n) := by
    calc
      _ ≤ Set.ncard
          (Set.univ : Set ((Fin (sA.eval n) → Bool) × (Fin (sB.eval n) → Bool))) :=
        Set.ncard_le_ncard (Set.subset_univ _)
      _ = 2 ^ (sA.eval n + sB.eval n) := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        simp [Fintype.card_prod, Fintype.card_bool, pow_add]
  exact_mod_cast hle

/-- **Eavesdropper guessing probability against a key-agreement protocol.** Given next-message maps
$A_{\mathrm{msg}}, B_{\mathrm{msg}}$, Alice's output-bit map $A_{\mathrm{out}}$, polynomials
$s_A, s_B, r$ with natural-number coefficients, a flat Boolean circuit $E$ encoded as a list of
(kind, references) gate pairs, and a security parameter $n \in \mathbb{N}$, the guessing
probability of $E$ at parameter $n$ is the rational fraction

$$
\frac{M}{2^{s_A(n) + s_B(n)}},
$$

where $M$ is the number of coin pairs $(r_A, r_B) \in \{0,1\}^{s_A(n)} \times \{0,1\}^{s_B(n)}$
for which $E$, decoded onto the length of the canonical bitstring encoding of the $r(n)$-round
transcript $T$ and evaluated on that encoded transcript, has a last gate value equal to
$A_{\mathrm{out}}(1^n, r_A, T)$.

Out-of-range input indices and references to non-earlier gates read as false; an empty gate list
has no last gate value and therefore has guessing probability $0$. When $s_A(n) = 0$ or
$s_B(n) = 0$, the denominator $2^{s_A(n) + s_B(n)}$ remains positive. This probability functional
is defined here and is not a named definition of any cited source. -/
noncomputable def guessProb
    (aMsg bMsg : List Bool × List Bool × List (List Bool) → List Bool)
    (aOut : List Bool × List Bool × List (List Bool) → Bool)
    (sA sB r : Polynomial ℕ) (E : List (ℕ × List ℕ)) (n : ℕ) : ℚ :=
  (Set.ncard
      {p : (Fin (sA.eval n) → Bool) × (Fin (sB.eval n) → Bool) |
        let u := List.replicate n true
        let rA := List.ofFn p.1
        let rB := List.ofFn p.2
        let tr := transcript aMsg bMsg n rA rB (r.eval n) []
        let enc := bitEncode tr
        (circuitEval (E.map (acGateOfPair (n := enc.length)))
          (fun i => enc.getD i.val false)).getLast? = some (aOut (u, rA, tr))} : ℚ) /
    (2 : ℚ) ^ (sA.eval n + sB.eval n)

theorem guessProb_nonneg
    (aMsg bMsg : List Bool × List Bool × List (List Bool) → List Bool)
    (aOut : List Bool × List Bool × List (List Bool) → Bool)
    (sA sB r : Polynomial ℕ) (E : List (ℕ × List ℕ)) (n : ℕ) :
    0 ≤ guessProb aMsg bMsg aOut sA sB r E n := by
  unfold guessProb
  positivity

theorem guessProb_le_one
    (aMsg bMsg : List Bool × List Bool × List (List Bool) → List Bool)
    (aOut : List Bool × List Bool × List (List Bool) → Bool)
    (sA sB r : Polynomial ℕ) (E : List (ℕ × List ℕ)) (n : ℕ) :
    guessProb aMsg bMsg aOut sA sB r E n ≤ 1 := by
  unfold guessProb
  rw [div_le_one (by positivity)]
  have hle : Set.ncard
      {p : (Fin (sA.eval n) → Bool) × (Fin (sB.eval n) → Bool) |
        let u := List.replicate n true
        let rA := List.ofFn p.1
        let rB := List.ofFn p.2
        let tr := transcript aMsg bMsg n rA rB (r.eval n) []
        let enc := bitEncode tr
        (circuitEval (E.map (acGateOfPair (n := enc.length)))
          (fun i => enc.getD i.val false)).getLast? = some (aOut (u, rA, tr))} ≤
      2 ^ (sA.eval n + sB.eval n) := by
    calc
      _ ≤ Set.ncard
          (Set.univ : Set ((Fin (sA.eval n) → Bool) × (Fin (sB.eval n) → Bool))) :=
        Set.ncard_le_ncard (Set.subset_univ _)
      _ = 2 ^ (sA.eval n + sB.eval n) := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        simp [Fintype.card_prod, Fintype.card_bool, pow_add]
  exact_mod_cast hle

/-- **Key-agreement protocols secure against polynomial-size circuits.** A tuple of four functions
$(A_{\mathrm{msg}}, B_{\mathrm{msg}}, A_{\mathrm{out}}, B_{\mathrm{out}})$ and four polynomials
$(s_A, s_B, r, q)$ with natural-number coefficients forms a key-agreement protocol when the
following four conditions hold:

1. *Uniform polynomial-time parties*: $A_{\mathrm{msg}}$, $B_{\mathrm{msg}}$,
   $A_{\mathrm{out}}$, and $B_{\mathrm{out}}$ are polynomial-time computable with respect to the
   canonical bitstring encodings.
2. *Polynomially bounded messages*: for every $n \in \mathbb{N}$ and all coin strings
   $r_A \in \{0,1\}^{s_A(n)}$ and $r_B \in \{0,1\}^{s_B(n)}$, every message in the $r(n)$-round
   transcript on input $1^n$ has length at most $q(n)$. Because each round appends to the
   transcript, every intermediate transcript also has polynomially bounded bitstring length, so
   both parties run in total time polynomial in $n$.
3. *Agreement*: the disagreement probability $1 - \Pr[k_A = k_B]$ is negligible in $n$: for every
   $c \in \mathbb{N}$ there is $N \in \mathbb{N}$ such that $1 - \Pr[k_A = k_B] \le 1/n^c$ for all
   $n \ge N$ (with the convention $1/0 = 0$ when $n = 0$).
4. *Eavesdropper security*: for every family $(E_n)$ of encoded flat Boolean circuits and every
   polynomial $p$ with natural-number coefficients such that $E_n$ has at most $p(n)$ gates for
   every $n$, the excess guessing probability $\Pr[E_n(\mathrm{tr}) = k_A] - 1/2$ is negligible
   in $n$, where $E_n$ is evaluated on the canonical bitstring encoding of the transcript.

Source: [R. Impagliazzo and S. Rudich, *Limits on the Provable Consequences of One-way
Permutations* (§2, p. 5)][impagliazzo1995limits], conference version in *Proceedings of the 21st
Annual ACM Symposium on Theory of Computing* (STOC 1989) (not read; unverified);
[R. Impagliazzo, *A Personal View of Average-Case Complexity* (§2.4–2.5,
pp. 7–9)][impagliazzo1995average], conference version in *Proceedings of the 10th Annual Structure
in Complexity Theory Conference* (1995) (not read; unverified); [B. Barak and
M. Mahmoody-Ghidary, *Merkle Puzzles are Optimal* (§3, p. 3)][barak2008merkle], conference version
in *Advances in Cryptology: CRYPTO 2009* (not read; unverified). Departures defined here:
interactive PPT algorithms are represented by polynomial-time next-message and output functions
with explicit polynomial bounds $(s_A, s_B, r, q)$ rather than Turing machines sharing a
communication tape; Impagliazzo and Rudich (§2, p. 5) use $l$-bit secrets, impose no lower bound
on the agreement probability $\alpha(l)$, and measure security relative to it (a PPT eavesdropper
breaks the protocol by guessing Bob's secret with probability $\alpha(l)/\mathrm{poly}(l)$),
whereas here outputs are single bits $k_A, k_B$, the disagreement probability
$1 - \Pr[k_A = k_B]$ must be negligible, and security is against non-uniform families of
polynomial-size flat Boolean circuits predicting $k_A$ with probability at most $1/2$ plus a
negligible function. -/
def IsKeyAgreementProtocol
    (aMsg bMsg : List Bool × List Bool × List (List Bool) → List Bool)
    (aOut bOut : List Bool × List Bool × List (List Bool) → Bool)
    (sA sB r q : Polynomial ℕ) : Prop :=
  IsPolyTime aMsg ∧ IsPolyTime bMsg ∧ IsPolyTime aOut ∧ IsPolyTime bOut ∧
  (∀ n (rA : Fin (sA.eval n) → Bool) (rB : Fin (sB.eval n) → Bool),
    ∀ m ∈ transcript aMsg bMsg n (List.ofFn rA) (List.ofFn rB) (r.eval n) [],
      m.length ≤ q.eval n) ∧
  Negligible (fun n => 1 - agreeProb aMsg bMsg aOut bOut sA sB r n) ∧
  ∀ (E : (n : ℕ) → List (ℕ × List ℕ)) (p : Polynomial ℕ),
    (∀ n, (E n).length ≤ p.eval n) →
      Negligible (fun n => guessProb aMsg bMsg aOut sA sB r (E n) n - 1 / 2)

/-- **Key-agreement protocols exist.** There exist polynomial-time next-message functions
$A_{\mathrm{msg}}, B_{\mathrm{msg}}$, polynomial-time output-bit functions
$A_{\mathrm{out}}, B_{\mathrm{out}}$, and polynomials $s_A, s_B, r, q$ with natural-number
coefficients forming a key-agreement protocol secure against every family of polynomial-size flat
Boolean circuits: on unary input $1^n$ with independent uniform coins
$(r_A, r_B) \in \{0,1\}^{s_A(n)} \times \{0,1\}^{s_B(n)}$, the parties exchange $r(n)$ pairs of
messages of length at most $q(n)$ and output bits $k_A, k_B$ with $1 - \Pr[k_A = k_B]$ negligible
in $n$ and $\Pr[E_n(\mathrm{tr}) = k_A] - 1/2$ negligible in $n$ for every polynomial-size circuit
family $(E_n)$.

Source: [R. Impagliazzo and S. Rudich, *Limits on the Provable Consequences of One-way
Permutations* (§1, pp. 1–5, and §2, p. 5)][impagliazzo1995limits], conference version in
*Proceedings of the 21st Annual ACM Symposium on Theory of Computing* (STOC 1989) (not read;
unverified); [R. Impagliazzo, *A Personal View of Average-Case Complexity* (§2.4–2.5,
pp. 7–9)][impagliazzo1995average], conference version in *Proceedings of the 10th Annual Structure
in Complexity Theory Conference* (1995) (not read; unverified); [B. Barak and
M. Mahmoody-Ghidary, *Merkle Puzzles are Optimal* (§1, pp. 1–2, and §3, p. 3)][barak2008merkle],
conference version in *Advances in Cryptology: CRYPTO 2009* (not read; unverified). The
single-bit, next-message-function, flat-circuit formulation is defined here to match the flat
Boolean circuit adversary model of one-way functions and public-key encryption. -/
def KeyAgreementExists : Prop :=
  ∃ (aMsg bMsg : List Bool × List Bool × List (List Bool) → List Bool)
    (aOut bOut : List Bool × List Bool × List (List Bool) → Bool)
    (sA sB r q : Polynomial ℕ),
    IsKeyAgreementProtocol aMsg bMsg aOut bOut sA sB r q

end Cslib.Complexity.KeyAgreement
