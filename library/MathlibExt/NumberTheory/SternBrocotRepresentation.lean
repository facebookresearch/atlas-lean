/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MallowsTree

/-!
# Stern–Brocot paths in the unit interval

A gap stores the numerator and denominator of each endpoint. Its mediant labels the
current vertex; the comparison with this label determines which endpoint to replace.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Stern–Brocot letters.** The alphabet of Stern–Brocot representations: the two letters
$L$ ("left") and $R$ ("right").

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Definition 2. -/
inductive SternBrocotLetter
  | L
  | R
  deriving DecidableEq

/-- **Mediant of a gap.** For a gap bounded by two fractions $n_1/m_1$ and $n_2/m_2$, each encoded
as the pair (numerator, denominator) of natural numbers, the mediant is the fraction
$(n_1 + n_2)/(m_1 + m_2)$, encoded as the pair $(n_1 + n_2, m_1 + m_2)$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Definition 1 (mediant construction). -/
def gapMediant (I : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (I.1.1 + I.2.1, I.1.2 + I.2.2)

/-- **Children in the Stern–Brocot tree.** Fractions are pairs $(n, m)$ of natural numbers
(numerator, denominator), and the mediant of $a = n_1/m_1$ and $b = n_2/m_2$ is
$a \oplus b = (n_1 + n_2)/(m_1 + m_2)$. The child of a gap $(a, b)$ in direction $L$ is the
gap $(a, a \oplus b)$, and its child in direction $R$ is the gap $(a \oplus b, b)$. For the gap
of a Stern–Brocot vertex, whose label is $a \oplus b$, these are the gaps of its left and right
children.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Definition 1. -/
def sternBrocotChild (I : (ℕ × ℕ) × (ℕ × ℕ)) : SternBrocotLetter → (ℕ × ℕ) × (ℕ × ℕ)
  | .L => (I.1, gapMediant I)
  | .R => (gapMediant I, I.2)

/-- **The Stern–Brocot choice at a vertex.** Let $\alpha$ be a real number and let $(a, b)$ be
a gap with fractions $a = n_1/m_1$ and $b = n_2/m_2$ (pairs of natural numbers). The letter
chosen at $(a, b)$ is $L$ if $\alpha$ is less than the real number $(n_1 + n_2)/(m_1 + m_2)$,
the value of the mediant of $a$ and $b$ (the label of the Stern–Brocot vertex with this gap),
and $R$ otherwise.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Definition 2. -/
noncomputable def sternBrocotChoose (α : ℝ) (I : (ℕ × ℕ) × (ℕ × ℕ)) : SternBrocotLetter :=
  if α < natPairToReal (gapMediant I) then .L else .R

/-- **Gaps along the Stern–Brocot path.** Fractions are pairs (numerator, denominator) of
natural numbers, and the mediant $a \oplus b$ of $a = n_1/m_1$ and $b = n_2/m_2$ is
$(n_1 + n_2)/(m_1 + m_2)$. For a real number $\alpha$, the gaps $I_0(\alpha), I_1(\alpha), \dots$
are defined by $I_0(\alpha) = (0/1, 1/1)$ and, if $I_j(\alpha) = (a, b)$, by
$I_{j+1}(\alpha) = (a, a \oplus b)$ when $\alpha < a \oplus b$ (as real numbers) and
$I_{j+1}(\alpha) = (a \oplus b, b)$ otherwise. The gap $I_j(\alpha)$ is that of the Stern–Brocot
vertex visited at step $j + 1$, whose label is the fraction $f_{j+1}(\alpha)$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Definition 2. -/
noncomputable def sternBrocotInterval (α : ℝ) : ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((0, 1), (1, 1))
  | j + 1 => sternBrocotChild (sternBrocotInterval α j)
      (sternBrocotChoose α (sternBrocotInterval α j))

/-- **Fractions on the Stern–Brocot path.** Fractions are pairs (numerator, denominator) of
natural numbers, and the mediant $a \oplus b$ of $a = n_1/m_1$ and $b = n_2/m_2$ is
$(n_1 + n_2)/(m_1 + m_2)$. For a real number $\alpha$, start with the gap $(0/1, 1/1)$; at each
step pass from the gap $(a, b)$ to $(a, a \oplus b)$ if $\alpha < a \oplus b$ (as real numbers)
and to $(a \oplus b, b)$ otherwise. For $j \ge 0$, the fraction $f_{j+1}(\alpha)$ is the mediant
of the gap reached after $j$ steps; in particular $f_1(\alpha) = 1/2$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Definition 2. -/
noncomputable def sternBrocotFrac (α : ℝ) (j : ℕ) : ℕ × ℕ :=
  gapMediant (sternBrocotInterval α j)

/-- **Stern–Brocot representation.** For a real number $\alpha$, the Stern–Brocot representation
$SB(\alpha) = SB_1(\alpha) SB_2(\alpha) \cdots$ is the infinite sequence over $\{L, R\}$ obtained
by walking down the Stern–Brocot tree from its vertex $1/2$, the vertex with gap $(0/1, 1/1)$.
The vertex with gap $(a, b)$ has label the mediant $a \oplus b$ and children with gaps
$(a, a \oplus b)$ (left) and $(a \oplus b, b)$ (right). If $f_j(\alpha)$ is the label of the
$j$-th vertex of the walk, then $SB_j(\alpha) = L$ and the walk moves to the left child when
$\alpha < f_j(\alpha)$; otherwise $SB_j(\alpha) = R$ and the walk moves to the right child.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Definition 2. -/
noncomputable def sternBrocotRep (α : ℝ) (j : ℕ) : SternBrocotLetter :=
  sternBrocotChoose α (sternBrocotInterval α j)

end

end MetaMathlibExt
