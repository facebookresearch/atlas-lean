/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth
public import MathlibExt.NumberTheory.MallowsTree
public import MathlibExt.NumberTheory.SternBrocotRepresentation

/-!
# The parity sequence of a Stern–Brocot path

The Stern–Brocot path and its parity sequence start at index zero.
The admissible sequences, the odd positions of a parity sequence and Hida's maps between the two
trees are defined here too.

## References

* [T. Hida, *The Mallows Representation of the Irrational Numbers* (§§2–3)][hida2025mallows].
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The parity alphabet.** The parity alphabet consists of the four letters $O_L$, $E_R$, $O_R$
and $E_L$. The intermediate set $I$ linking the Stern–Brocot and Mallows representations is a set
of infinite sequences over this alphabet.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 3. -/
inductive MallowsParityLetter
  | OL
  | ER
  | OR
  | EL
  deriving DecidableEq

/-- **Transition rule of the parity sequence.** The map $\mathrm{step}$ sends a letter of the
parity alphabet $\{O_L, E_R, O_R, E_L\}$ and a letter of $\{L, R\}$ to a letter of the parity
alphabet, by $\mathrm{step}(O_L, L) = O_L$, $\mathrm{step}(O_L, R) = E_R$,
$\mathrm{step}(E_R, L) = O_R$, $\mathrm{step}(E_R, R) = O_L$, $\mathrm{step}(O_R, L) = E_L$,
$\mathrm{step}(O_R, R) = O_R$, $\mathrm{step}(E_L, L) = O_R$ and $\mathrm{step}(E_L, R) = O_L$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 3 (definition of `Q`, Figure 5). -/
def mallowsQStep : MallowsParityLetter → SternBrocotLetter → MallowsParityLetter
  | .OL, .L => .OL
  | .OL, .R => .ER
  | .ER, .L => .OR
  | .ER, .R => .OL
  | .OR, .L => .EL
  | .OR, .R => .OR
  | .EL, .L => .OR
  | .EL, .R => .OL

/-- **The parity sequence of a Stern–Brocot word.** Let $x = x_0 x_1 x_2 \cdots$ be an infinite
word over $\{L, R\}$. Its parity sequence $Q(x) = Q_0 Q_1 Q_2 \cdots$ over the parity alphabet
$\{O_L, E_R, O_R, E_L\}$ is defined by $Q_0 = O_L$ and $Q_{j+1} = \mathrm{step}(Q_j, x_j)$ for
every $j \ge 0$, where $\mathrm{step}$ is the transition rule of the parity sequence.

Indices start at $0$ here; the source numbers from $1$, so $Q_0$ is the source's $Q_1(x)$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 3. -/
def mallowsQ (x : ℕ → SternBrocotLetter) : ℕ → MallowsParityLetter
  | 0 => .OL
  | j + 1 => mallowsQStep (mallowsQ x j) (x j)

/-- **The map $\varphi_{SBT}$.** Let $a = n_1/m_1$ and $b = n_2/m_2$ be fractions, given by
numerator and denominator, and consider the Stern–Brocot vertex with gap $(a, b)$: its label is
the mediant $f = a \oplus b = (n_1 + n_2)/(m_1 + m_2)$, and its left and right children have
labels $l = a \oplus f$ and $r = f \oplus b$. Then $\varphi_{SBT}$ of this vertex is the pair
$\langle l, f \rangle$ if the numerator of $l$ is even, and $\langle f, r \rangle$ otherwise.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 2.3 (definition of `φ_SBT`). -/
def sternBrocotPhi (I : (ℕ × ℕ) × (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if (gapMediant (I.1, gapMediant I)).1 % 2 = 0 then
    [gapMediant (I.1, gapMediant I), gapMediant I]
  else [gapMediant I, gapMediant (gapMediant I, I.2)]

/-- **The map $\psi_{SBT}$.** Encode a Stern–Brocot vertex by its gap $(a, b)$ of fractions: its
label is the mediant $a \oplus b$ (numerators added, denominators added), and its left and right
children are the vertices with gaps $(a, a \oplus b)$ and $(a \oplus b, b)$. Let $v_L$ and $v_R$
be the left and right children of a vertex $v$. If the label of $v_L$ has odd numerator, then
$\psi_{SBT}(v)$ is the list consisting of $v_L$ followed by the left and right children of
$v_R$; otherwise it is the list consisting of the left and right children of $v_L$ followed by
$v_R$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 2.3 (definition of `ψ_SBT`). -/
def sternBrocotPsi (I : (ℕ × ℕ) × (ℕ × ℕ)) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  if (gapMediant (I.1, gapMediant I)).1 % 2 = 1 then
    [(I.1, gapMediant I), (gapMediant I, gapMediant (gapMediant I, I.2)),
      (gapMediant (gapMediant I, I.2), I.2)]
  else
    [(I.1, gapMediant (I.1, gapMediant I)), (gapMediant (I.1, gapMediant I), gapMediant I),
      (gapMediant I, I.2)]

/-- **The admissible parity sequences $I$.** The set $I$ consists of the infinite sequences
$x = (x_0, x_1, \dots)$ over the alphabet $\{O_L, E_R, O_R, E_L\}$ such that $x_0 = O_L$; no two
consecutive terms $(x_j, x_{j+1})$ form one of the pairs $(O_L, O_R)$, $(O_L, E_L)$,
$(E_R, E_L)$, $(E_R, E_R)$, $(O_R, O_L)$, $(O_R, E_R)$, $(E_L, E_L)$, $(E_L, E_R)$; $x$ is not
eventually constant equal to $O_L$, nor eventually constant equal to $O_R$; and no tail of $x$
is the periodic sequence $(O_L, E_R, O_L, E_R, \dots)$ or $(O_R, E_L, O_R, E_L, \dots)$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 3. -/
def mallowsAdmissible : Set (ℕ → MallowsParityLetter) :=
  {x | x 0 = .OL ∧
    (∀ j, (x j, x (j + 1)) ∉ [(.OL, .OR), (.OL, .EL), (.ER, .EL), (.ER, .ER), (.OR, .OL),
      (.OR, .ER), (.EL, .EL), (.EL, .ER)]) ∧
    (¬ ∃ j₀, ∀ j, j₀ ≤ j → x j = .OL) ∧ (¬ ∃ j₀, ∀ j, j₀ ≤ j → x j = .OR) ∧
    (¬ ∃ j₀, ∀ t, x (j₀ + 2 * t) = .OL ∧ x (j₀ + 2 * t + 1) = .ER) ∧
    (¬ ∃ j₀, ∀ t, x (j₀ + 2 * t) = .OR ∧ x (j₀ + 2 * t + 1) = .EL)}

/-- **Odd positions of a parity sequence.** Let $x = x_0 x_1 x_2 \cdots$ be an infinite sequence
over the parity alphabet $\{O_L, E_R, O_R, E_L\}$, and call a position $j \ge 0$ odd when
$x_j \in \{O_L, O_R\}$. For $i \ge 0$, the $i$-th odd position of $x$ is the $(i+1)$-st smallest
odd position of $x$, and it is $0$ by convention when $x$ has at most $i$ odd positions.

In the source, positions are numbered from $1$ and the odd positions are enumerated as
$o(1) < o(2) < \cdots$; the $i$-th odd position here is $o(i+1) - 1$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 3. -/
noncomputable def mallowsOddIndex (x : ℕ → MallowsParityLetter) : ℕ → ℕ :=
  Nat.nth fun j => x j = .OL ∨ x j = .OR

end

end MetaMathlibExt
