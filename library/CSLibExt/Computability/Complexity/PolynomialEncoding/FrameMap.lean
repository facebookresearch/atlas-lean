/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.CookLevin
import Mathlib.Tactic.FinCases

/-!
# Finite-state scans inside self-delimiting frames

`frameMap step finish q₀` runs the finite-state scan `scan step finish q₀` on the payload of every
frame of a sequence of self-delimiting frames and frames each result again
(`frameMap_frames`). It is itself a finite-state scan, so it takes polynomial time
(`polyFrameMap`), and its own step function can be mapped over a second level of frames.
`framesFlag` tests whether a bit string is a sequence of complete frames, and `frameMarks` emits
one bit per complete frame; both are given by their step functions, so that they can run inside
`frameMap`.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.FrameMap

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan

variable {Q : Type}

theorem delimit_append (c s : List Bool) :
    delimit (c ++ s) = c.flatMap (fun b => [true, b]) ++ delimit s := by
  induction c with
  | nil => rfl
  | cons b c ih => simp [delimit, ih]

/-- **Step map of a finite-state scan mapped over self-delimiting blocks.** Write
$\mathbb{B} = \{\mathrm{true}, \mathrm{false}\}$, $\mathbb{B}^*$ for the set of bit strings, $()$
for the empty one, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_k, \mathrm{false})$
for the self-delimiting form of a bit string $p = (p_1, \dots, p_k)$. Let $Q$ be a set,
$\sigma : Q \times \mathbb{B} \to Q \times \mathbb{B}^*$ a step map,
$\varphi : Q \to \mathbb{B}^*$ a final-output map and $q_0 \in Q$. The step map
$\hat\sigma : (\mathbb{B} \times Q) \times \mathbb{B} \to (\mathbb{B} \times Q) \times \mathbb{B}^*$
is given, for $q \in Q$ and $b \in \mathbb{B}$, by

$$
\begin{aligned}
\hat\sigma((\mathrm{true}, q), b) &= ((\mathrm{false}, q'),
  (\mathrm{true}, w_1, \dots, \mathrm{true}, w_k))
  \quad \text{where } (q', (w_1, \dots, w_k)) = \sigma(q, b), \\
\hat\sigma((\mathrm{false}, q), \mathrm{true}) &= ((\mathrm{true}, q), ()), \\
\hat\sigma((\mathrm{false}, q), \mathrm{false}) &= ((\mathrm{false}, q_0), \delta(\varphi(q))).
\end{aligned}
$$

The first component of a state records that the next bit read is a payload bit: payload bits are
fed to $\sigma$, each bit $\sigma$ writes is written preceded by $\mathrm{true}$, and the bit
$\mathrm{false}$ that closes a block writes $\delta(\varphi(q))$ at the state $q$ reached and
restarts $\sigma$ at $q_0$.

Source: derived here. -/
def frameStep (step : Q → Bool → Q × List Bool) (finish : Q → List Bool) (q₀ : Q) :
    Bool × Q → Bool → (Bool × Q) × List Bool
  | (true, q), b => ((false, (step q b).1), (step q b).2.flatMap fun c => [true, c])
  | (false, q), true => ((true, q), [])
  | (false, q), false => ((false, q₀), delimit (finish q))

/-- **Mapping a finite-state scan over self-delimiting blocks.** Write
$\mathbb{B} = \{\mathrm{true}, \mathrm{false}\}$, $\mathbb{B}^*$ for the set of bit strings and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_k, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_k)$. A *finite-state scan* with states
$P$, step map $\tau : P \times \mathbb{B} \to P \times \mathbb{B}^*$, final-output map
$\psi : P \to \mathbb{B}^*$ and initial state $r_0$ sends $(x_1, \dots, x_m)$ to the concatenation
$u_1 \cdots u_m \, \psi(r_m)$, where $(r_i, u_i) = \tau(r_{i-1}, x_i)$ for $1 \le i \le m$.

Let $Q$ be a set, $\sigma : Q \times \mathbb{B} \to Q \times \mathbb{B}^*$ a step map,
$\varphi : Q \to \mathbb{B}^*$ a final-output map and $q_0 \in Q$. The map
$M_{\sigma, \varphi, q_0} : \mathbb{B}^* \to \mathbb{B}^*$ is the finite-state scan with states
$\mathbb{B} \times Q$, initial state $(\mathrm{false}, q_0)$, empty final output, and these steps:
in a state $(\mathrm{true}, q)$ it reads a bit $b$, moves to $(\mathrm{false}, q')$ and writes
$(\mathrm{true}, w_1, \dots, \mathrm{true}, w_k)$, where $\sigma(q, b) = (q', (w_1, \dots, w_k))$;
in a state $(\mathrm{false}, q)$ it moves to $(\mathrm{true}, q)$ on reading $\mathrm{true}$,
writing nothing, and to $(\mathrm{false}, q_0)$ on reading $\mathrm{false}$, writing
$\delta(\varphi(q))$.

Source: derived here. -/
def frameMap (step : Q → Bool → Q × List Bool) (finish : Q → List Bool) (q₀ : Q) :
    List Bool → List Bool :=
  scan (frameStep step finish q₀) (fun _ => []) (false, q₀)

private theorem frameMap_frame (step : Q → Bool → Q × List Bool) (finish : Q → List Bool)
    (q₀ : Q) (p r : List Bool) (q : Q) :
    scan (frameStep step finish q₀) (fun _ => []) (false, q) (delimit p ++ r) =
      delimit (scan step finish q p) ++ frameMap step finish q₀ r := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [delimit, List.cons_append, scan, frameStep, List.nil_append]
    rw [ih, ← List.append_assoc, ← delimit_append]

/-- **Correctness of mapping a finite-state scan over self-delimiting blocks.** Write
$\mathbb{B} = \{\mathrm{true}, \mathrm{false}\}$, $\mathbb{B}^*$ for the set of bit strings and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_k, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_k)$. Let $Q$ be a set,
$\sigma : Q \times \mathbb{B} \to Q \times \mathbb{B}^*$ a step map,
$\varphi : Q \to \mathbb{B}^*$ a final-output map and $q_0 \in Q$. Let $S$ be the finite-state
scan that sends $(x_1, \dots, x_m)$ to $w_1 \cdots w_m \, \varphi(q_m)$, where
$(q_i, w_i) = \sigma(q_{i-1}, x_i)$ for $1 \le i \le m$. Let $M$ be the finite-state scan with
states $\mathbb{B} \times Q$, initial state $(\mathrm{false}, q_0)$ and empty final output that,
in a state $(\mathrm{true}, q)$, reads a bit $b$, moves to $(\mathrm{false}, q')$ and writes each
bit of $w$ preceded by $\mathrm{true}$, where $(q', w) = \sigma(q, b)$, and, in a state
$(\mathrm{false}, q)$, moves to $(\mathrm{true}, q)$ on reading $\mathrm{true}$, writing nothing,
and to $(\mathrm{false}, q_0)$ on reading $\mathrm{false}$, writing $\delta(\varphi(q))$. Then
for every $n \ge 0$ and all bit strings $p_1, \dots, p_n$,

$$
M(\delta(p_1) \cdots \delta(p_n)) = \delta(S(p_1)) \cdots \delta(S(p_n)),
$$

both sides being empty when $n = 0$.

Source: derived here. -/
theorem frameMap_frames (step : Q → Bool → Q × List Bool) (finish : Q → List Bool) (q₀ : Q)
    (ps : List (List Bool)) :
    frameMap step finish q₀ (ps.map delimit).flatten =
      (ps.map fun p => delimit (scan step finish q₀ p)).flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [frameMap, frameMap_frame, ih]

/-- **Mapping a finite-state scan over self-delimiting blocks takes polynomial time.** Write
$\mathbb{B} = \{\mathrm{true}, \mathrm{false}\}$, $\mathbb{B}^*$ for the set of bit strings and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_k, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_k)$. Let $Q$ be a finite set,
$\sigma : Q \times \mathbb{B} \to Q \times \mathbb{B}^*$ a step map,
$\varphi : Q \to \mathbb{B}^*$ a final-output map and $q_0 \in Q$. Let $M$ be the finite-state
scan with states $\mathbb{B} \times Q$, initial state $(\mathrm{false}, q_0)$ and empty final
output that, in a state $(\mathrm{true}, q)$, reads a bit $b$, moves to $(\mathrm{false}, q')$
and writes each bit of $w$ preceded by $\mathrm{true}$, where $(q', w) = \sigma(q, b)$, and, in a
state $(\mathrm{false}, q)$, moves to $(\mathrm{true}, q)$ on reading $\mathrm{true}$, writing
nothing, and to $(\mathrm{false}, q_0)$ on reading $\mathrm{false}$, writing $\delta(\varphi(q))$.
Then $M : \mathbb{B}^* \to \mathbb{B}^*$ is polynomial-time computable with respect to the
canonical bitstring encodings.

Source: derived here. -/
theorem polyFrameMap [Finite Q] (step : Q → Bool → Q × List Bool) (finish : Q → List Bool)
    (q₀ : Q) : IsPolyTime (frameMap step finish q₀) :=
  polyScan _ _ _

/-! ### Testing framing and counting frames -/

/-- **Step map of the test for sequences of self-delimiting blocks.** Write
$\mathbb{B} = \{\mathrm{true}, \mathrm{false}\}$, $\mathbb{B}^*$ for the set of bit strings and
$()$ for the empty one. The step map
$\tau : \{0, 1, 2\} \times \mathbb{B} \to \{0, 1, 2\} \times \mathbb{B}^*$ writes nothing and moves
from state $2$ to state $1$ on either bit, and from state $0$ or $1$ to state $2$ on reading
$\mathrm{true}$ and to state $0$ on reading $\mathrm{false}$:

$$
\tau(2, b) = (1, ()), \qquad \tau(q, \mathrm{true}) = (2, ()), \qquad
\tau(q, \mathrm{false}) = (0, ()) \qquad (q \in \{0, 1\},\ b \in \mathbb{B}).
$$

State $0$ marks a block boundary, state $1$ follows a payload bit, and state $2$ expects one.

Source: derived here. -/
def framesStep (q : Fin 3) (b : Bool) : Fin 3 × List Bool :=
  (if q = 2 then 1 else if b then 2 else 0, [])

/-- **Final output of the test for sequences of self-delimiting blocks.** Write
$\mathbb{B}^*$ for the set of bit strings over $\{\mathrm{true}, \mathrm{false}\}$. The map
$\psi : \{0, 1, 2\} \to \mathbb{B}^*$ sends the state $0$ to the empty bit string and the states
$1$ and $2$ to the one-bit string $(\mathrm{false})$.

Source: derived here. -/
def framesFinish (q : Fin 3) : List Bool := if q = 0 then [] else [false]

/-- **Test for sequences of self-delimiting blocks.** Write
$\mathbb{B} = \{\mathrm{true}, \mathrm{false}\}$ and $\mathbb{B}^*$ for the set of bit strings.
The test $F : \mathbb{B}^* \to \mathbb{B}^*$ is the finite-state scan with states $\{0, 1, 2\}$
and initial state $0$ that writes nothing while it reads; it moves from state $2$ to state $1$ on
either bit, and from state $0$ or $1$ to state $2$ on reading $\mathrm{true}$ and to state $0$ on
reading $\mathrm{false}$. At the end of the input it writes nothing in state $0$ and the one-bit
string $(\mathrm{false})$ in states $1$ and $2$.

Source: derived here. -/
def framesFlag : List Bool → List Bool := scan framesStep framesFinish 0

private theorem framesFlag_frame (p r : List Bool) (q : Fin 3) (hq : q ≠ 2) :
    scan framesStep framesFinish q (delimit p ++ r) = framesFlag r := by
  induction p generalizing q with
  | nil => simp [delimit, scan, framesStep, hq, framesFlag]
  | cons b p ih =>
    simpa [delimit, scan, framesStep, hq] using ih 1 (by decide)

private theorem framesFlag_bad (x : List Bool) (h : undelimit x = none) (q : Fin 3)
    (hq : q ≠ 2) (hne : q = 0 → x ≠ []) : scan framesStep framesFinish q x = [false] := by
  induction x using undelimit.induct generalizing q with
  | case1 r => simp [undelimit] at h
  | case2 b r ih =>
    have hr : undelimit r = none := by simpa [undelimit] using h
    simpa [scan, framesStep, hq] using ih hr 1 (by decide) (fun h => absurd h (by decide))
  | case3 x h₁ h₂ =>
    have hx : x = [] ∨ x = [true] := by
      cases x with
      | nil => simp
      | cons b xs => cases b <;> cases xs <;> simp_all
    rcases hx with rfl | rfl
    · fin_cases q <;> simp_all [scan, framesFinish]
    · simp [scan, framesStep, hq, framesFinish]

/-- **A bit string without a first self-delimiting block is no sequence of such blocks.** Write
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_k, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_k)$. Let $x$ be a nonempty bit string on
which parsing one self-delimiting block from the front fails, that is, $x$ has no prefix of the
form $\delta(p)$. Then parsing $x$ into self-delimiting blocks fails: $x$ is not a concatenation
$\delta(p_1) \cdots \delta(p_n)$ of the self-delimiting forms of bit strings $p_1, \dots, p_n$.

Source: derived here. -/
theorem undelimitBlocks_of_undelimit_none {x : List Bool} (hx : x ≠ []) (h : undelimit x = none) :
    undelimitBlocks x = none := by
  cases x with
  | nil => exact absurd rfl hx
  | cons b x =>
    unfold undelimitBlocks
    simp [undelimitBlocksAux, h]

/-- **Correctness of the test for sequences of self-delimiting blocks.** Write
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_k, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_k)$. Let $F$ be the finite-state scan
with states $\{0, 1, 2\}$ and initial state $0$ that writes nothing while it reads, moves from
state $2$ to state $1$ on either bit, and from state $0$ or $1$ to state $2$ on reading
$\mathrm{true}$ and to state $0$ on reading $\mathrm{false}$, and at the end of the input writes
nothing in state $0$ and $(\mathrm{false})$ in states $1$ and $2$. For every bit string $x$,
$F(x)$ is the empty bit string if $x = \delta(p_1) \cdots \delta(p_n)$ for some $n \ge 0$ and bit
strings $p_1, \dots, p_n$ (the empty $x$ included), and $F(x) = (\mathrm{false})$ otherwise.

Source: derived here. -/
theorem framesFlag_eq (x : List Bool) :
    framesFlag x = if (undelimitBlocks x).isSome then [] else [false] := by
  induction h : x.length using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    cases x with
    | nil => rfl
    | cons b x =>
      cases hu : undelimit (b :: x) with
      | none =>
        rw [undelimitBlocks_of_undelimit_none (by simp) hu]
        exact framesFlag_bad _ hu 0 (by decide) (by simp)
      | some pr =>
        obtain ⟨p, r⟩ := pr
        have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
        rw [he, framesFlag, framesFlag_frame _ _ _ (by decide), blocks_delimit]
        have hr : r.length < n := by
          rw [← h, he, List.length_append, length_delimit]; omega
        rw [ih _ hr r rfl]
        cases undelimitBlocks r <;> rfl

/-- **Step map of the counter of self-delimiting blocks.** Write
$\mathbb{B} = \{\mathrm{true}, \mathrm{false}\}$, $\mathbb{B}^*$ for the set of bit strings and
$()$ for the empty one. The step map
$\mu : \mathbb{B} \times \mathbb{B} \to \mathbb{B} \times \mathbb{B}^*$ is given by

$$
\mu(\mathrm{true}, b) = (\mathrm{false}, ()), \qquad
\mu(\mathrm{false}, \mathrm{true}) = (\mathrm{true}, ()), \qquad
\mu(\mathrm{false}, \mathrm{false}) = (\mathrm{false}, (\mathrm{true}))
$$

for $b \in \mathbb{B}$: the state $\mathrm{true}$ records that the next bit is a payload bit, and
each bit $\mathrm{false}$ that closes a block writes one bit $\mathrm{true}$.

Source: derived here. -/
def marksStep : Bool → Bool → Bool × List Bool
  | true, _ => (false, [])
  | false, true => (true, [])
  | false, false => (false, [true])

/-- **Counter of self-delimiting blocks.** Write $\mathbb{B} = \{\mathrm{true}, \mathrm{false}\}$
and $\mathbb{B}^*$ for the set of bit strings. The counter $C : \mathbb{B}^* \to \mathbb{B}^*$ is
the finite-state scan with states $\mathbb{B}$, initial state $\mathrm{false}$ and empty final
output that, in the state $\mathrm{true}$, moves to $\mathrm{false}$ on either bit, writing
nothing, and, in the state $\mathrm{false}$, moves to $\mathrm{true}$ on reading $\mathrm{true}$,
writing nothing, and stays in $\mathrm{false}$ on reading $\mathrm{false}$, writing the one-bit
string $(\mathrm{true})$.

Source: derived here. -/
def frameMarks : List Bool → List Bool := scan marksStep (fun _ => []) false

/-- **Correctness of the counter of self-delimiting blocks.** Write
$\mathbb{B} = \{\mathrm{true}, \mathrm{false}\}$ and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_k, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_k)$. Let $C$ be the finite-state scan with
states $\mathbb{B}$, initial state $\mathrm{false}$ and empty final output that, in the state
$\mathrm{true}$, moves to $\mathrm{false}$ on either bit, writing nothing, and, in the state
$\mathrm{false}$, moves to $\mathrm{true}$ on reading $\mathrm{true}$, writing nothing, and stays in
$\mathrm{false}$ on reading $\mathrm{false}$, writing $(\mathrm{true})$. Then for every $n \ge 0$
and all bit strings $p_1, \dots, p_n$, $C(\delta(p_1) \cdots \delta(p_n))$ is the string of $n$ bits
$\mathrm{true}$, empty when $n = 0$.

Source: derived here. -/
theorem frameMarks_frames (ps : List (List Bool)) :
    frameMarks (ps.map delimit).flatten = List.replicate ps.length true := by
  have one (p r : List Bool) : frameMarks (delimit p ++ r) = true :: frameMarks r := by
    induction p with
    | nil => rfl
    | cons b p ih => simpa [frameMarks, delimit, scan, marksStep] using ih
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [one, ih, List.replicate_succ]

/-- **Closing bit of a canonical binary natural.** `canonCloseBit l` is `[true]` when
`l = some false` and `[]` otherwise. Appended to a payload whose last bit is `l`, it gives the
canonical code of the natural the payload decodes to, since `decodeNat` reads a missing most
significant bit as `1` (`append_canonCloseBit`).

Source: derived here. -/
def canonCloseBit (l : Option Bool) : List Bool := if l = some false then [true] else []

/-- **Appending the closing bit gives the canonical code.** For every bit string `p`,
`p ++ canonCloseBit p.getLast? = bitEncode (decodeNat p)`.

Source: derived here. -/
theorem append_canonCloseBit (p : List Bool) :
    p ++ canonCloseBit p.getLast? = bitEncode (decodeNat p) := by
  rw [BinaryNatEncoding.bitEncode_nat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, canonCloseBit,
    Cslib.Complexity.FramedCNF.normalizeNat]
  split_ifs <;> simp

end Cslib.Complexity.PolynomialEncoding.FrameMap
