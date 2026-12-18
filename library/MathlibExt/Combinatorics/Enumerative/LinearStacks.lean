/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Linear stacks and zigzag stacks

A diagram on `[n] = {1, …, n}` draws the vertices `1, …, n` on a line and joins some pairs of
them by arcs above the line, with no loops and no multiple arcs; here it is a finite set `D` of
pairs `(i, j)` of naturals with `1 ≤ i < j ≤ n`. A *stack* is a noncrossing diagram: no two arcs
`(i₁, j₁)`, `(i₂, j₂)` with `i₁ < i₂ < j₁ < j₂` (Goldman, Istrail and Papadimitriou, 1999). A
stack is *`m`-regular* when every arc `(i, j)` has length `j - i ≥ m`, and *linear* when every
vertex has degree at most `2`. A *zigzag stack* is a stack of maximum degree `2` in which the two
arcs at a vertex of degree `2` lie on the same side of it, and an *`m`-reduced* zigzag stack
satisfies two further conditions on the left and right degrees of its vertices. For `m ≥ 2`, the
reduction `θ_m` replaces each arc `(i, j)` by `(i, j - m + 1)` (Chen, Deng and Du, 2005); Chen, Guo,
Sun and Wang (2014) show that it maps the `m`-regular linear stacks on `[n + m - 1]` bijectively
onto the `m`-reduced zigzag stacks on `[n]`, and enumerate both.

## Main definitions

* `ArcDiagram.diagrams`: the diagrams on `[n]`.
* `ArcDiagram.ldeg`, `ArcDiagram.rdeg`: the left and right degrees of a vertex.
* `ArcDiagram.IsStack`, `ArcDiagram.IsMRegular`, `ArcDiagram.IsLinear`: stacks, `m`-regularity
  and linearity.
* `ArcDiagram.IsZigzagStack`, `ArcDiagram.IsReducedZigzagStack`: zigzag stacks and
  `m`-reduced zigzag stacks.
* `ArcDiagram.reduce`: the reduction `θ_m`.
* `ArcDiagram.linearStackCount`, `ArcDiagram.zigzagStackCount`,
  `ArcDiagram.reducedZigzagStackCount`: the counts `r_m(n)`, `z(n)` and `z_m(n)`.

## References

* W. Y. C. Chen, Q.-H. Guo, L. H. Sun and J. Wang, *Zigzag stacks and `m`-regular linear
  stacks*, J. Comput. Biol. 21(12) (2014) 915–935; section numbers below are those of
  arXiv:1406.0947.
* W. Y. C. Chen, E. Y. P. Deng and R. R. X. Du, *Reduction of `m`-regular noncrossing
  partitions*, European J. Combin. 26(2) (2005) 237–243.
* D. Goldman, S. Istrail and C. H. Papadimitriou, *Algorithmic aspects of protein structure
  similarity*, Proc. 40th IEEE Symposium on Foundations of Computer Science (1999) 512–521.
-/

@[expose] public section

namespace ArcDiagram

open Finset

/-- **Diagrams on `[n]`.** A diagram on $[n] = \{1, \dots, n\}$ is a set of arcs $(i, j)$ with
$1 \le i < j \le n$, drawn above the line through the vertices $1, \dots, n$; it has no loops and
no multiple arcs. `diagrams n` is the finite set of all of them. -/
def diagrams (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  ((Icc 1 n ×ˢ Icc 1 n).filter fun a => a.1 < a.2).powerset

/-- **Left degree.** The number $\mathrm{ldeg}(v)$ of arcs $(u, v)$ of a diagram that end at the
vertex $v$, coming from a vertex $u < v$ (Chen, Guo, Sun and Wang, *J. Comput. Biol.* 21(12)
(2014), Section 1). -/
def ldeg (D : Finset (ℕ × ℕ)) (v : ℕ) : ℕ :=
  #{a ∈ D | a.2 = v}

/-- **Right degree.** The number $\mathrm{rdeg}(v)$ of arcs $(v, w)$ of a diagram that start at
the vertex $v$, going to a vertex $w > v$ (Chen, Guo, Sun and Wang, *J. Comput. Biol.* 21(12)
(2014), Section 1). -/
def rdeg (D : Finset (ℕ × ℕ)) (v : ℕ) : ℕ :=
  #{a ∈ D | a.1 = v}

/-- **Stack.** A stack on $[n]$ is a noncrossing diagram on $[n]$: a set of arcs $(i, j)$ with
$1 \le i < j \le n$, no two of which, $(i_1, j_1)$ and $(i_2, j_2)$, satisfy
$i_1 < i_2 < j_1 < j_2$ (Goldman, Istrail and Papadimitriou, Proc. 40th IEEE FOCS (1999) 512–521;
Chen, Guo, Sun and Wang, *J. Comput. Biol.* 21(12) (2014), Section 1). -/
def IsStack (n : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  (∀ a ∈ D, 1 ≤ a.1 ∧ a.1 < a.2 ∧ a.2 ≤ n) ∧
    ∀ a ∈ D, ∀ b ∈ D, ¬ (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2)

/-- **`m`-regular diagram.** A diagram is $m$-regular if every arc $(i, j)$ has length
$j - i \ge m$ (Chen, Guo, Sun and Wang, *J. Comput. Biol.* 21(12) (2014), Section 1). -/
def IsMRegular (m : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ a ∈ D, m ≤ a.2 - a.1

/-- **Linear diagram.** A diagram on $[n]$ is linear if every vertex $v \in [n]$ has degree
$\mathrm{ldeg}(v) + \mathrm{rdeg}(v) \le 2$ (Chen, Guo, Sun and Wang, *J. Comput. Biol.* 21(12)
(2014), Section 1). -/
def IsLinear (n : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ v ∈ Icc 1 n, ldeg D v + rdeg D v ≤ 2

/-- **Zigzag stack.** A zigzag stack on $[n]$ is a stack on $[n]$ of maximum degree $2$ in which
the two arcs at any vertex of degree $2$ lie on the same side of it: both end at it
($\mathrm{ldeg}(v) = 2$) or both start at it ($\mathrm{rdeg}(v) = 2$) (Chen, Guo, Sun and Wang,
*J. Comput. Biol.* 21(12) (2014), Section 1). -/
def IsZigzagStack (n : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  IsStack n D ∧ ∀ v ∈ Icc 1 n, ldeg D v + rdeg D v ≤ 2 ∧
    (ldeg D v + rdeg D v = 2 → ldeg D v = 2 ∨ rdeg D v = 2)

/-- **`m`-reduced zigzag stack.** A zigzag stack on $[n]$ is $m$-reduced if (a)
$\mathrm{ldeg}(i) + \mathrm{rdeg}(i + m - 1) \le 2$ for $1 \le i \le n - m + 1$, and (b) for
$1 \le i < j \le n$, if $\mathrm{ldeg}(i) > 0$ and $\mathrm{rdeg}(j) > 0$ then $j - i \ge m - 1$
(Chen, Guo, Sun and Wang, *J. Comput. Biol.* 21(12) (2014), Sections 1 and 3). -/
def IsReducedZigzagStack (m n : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  IsZigzagStack n D ∧
    (∀ i ∈ Icc 1 (n + 1 - m), ldeg D i + rdeg D (i + m - 1) ≤ 2) ∧
    ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, i < j → 0 < ldeg D i → 0 < rdeg D j → m - 1 ≤ j - i

instance (n : ℕ) (D : Finset (ℕ × ℕ)) : Decidable (IsStack n D) := by
  unfold IsStack; infer_instance

instance (m : ℕ) (D : Finset (ℕ × ℕ)) : Decidable (IsMRegular m D) := by
  unfold IsMRegular; infer_instance

instance (n : ℕ) (D : Finset (ℕ × ℕ)) : Decidable (IsLinear n D) := by
  unfold IsLinear; infer_instance

instance (n : ℕ) (D : Finset (ℕ × ℕ)) : Decidable (IsZigzagStack n D) := by
  unfold IsZigzagStack; infer_instance

instance (m n : ℕ) (D : Finset (ℕ × ℕ)) : Decidable (IsReducedZigzagStack m n D) := by
  unfold IsReducedZigzagStack; infer_instance

/-- **Reduction of a diagram.** For $m \ge 1$, the reduction $\theta_m$ replaces every arc $(i, j)$
of an $m$-regular diagram by the arc $(i, j - m + 1)$ (Chen, Deng and Du, *European J. Combin.*
26(2) (2005) 237–243; Chen, Guo, Sun and Wang, *J. Comput. Biol.* 21(12) (2014), Section 3, (3.1)).
The source applies it to the $m$-regular linear stacks on $[n + m - 1]$ and then deletes the
vertices $n + 1, \dots, n + m - 1$; a diagram here carries no vertex set, so the deletion leaves
nothing to do. -/
def reduce (m : ℕ) (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  D.image fun a => (a.1, a.2 - (m - 1))

/-- **Number of `m`-regular linear stacks.** $r_m(n)$ is the number of $m$-regular linear stacks
on $[n]$; $r_m(0) = 1$, the empty stack (Chen, Guo, Sun and Wang, *J. Comput. Biol.* 21(12)
(2014), Section 1). -/
def linearStackCount (m n : ℕ) : ℕ :=
  #{D ∈ diagrams n | IsStack n D ∧ IsMRegular m D ∧ IsLinear n D}

/-- **Number of zigzag stacks.** $z(n)$ is the number of zigzag stacks on $[n]$; $z(0) = 1$, the
empty stack (Chen, Guo, Sun and Wang, *J. Comput. Biol.* 21(12) (2014), Section 2). -/
def zigzagStackCount (n : ℕ) : ℕ :=
  #{D ∈ diagrams n | IsZigzagStack n D}

/-- **Number of `m`-reduced zigzag stacks.** $z_m(n)$ is the number of $m$-reduced zigzag
stacks on $[n]$; $z_m(0) = 1$, the empty stack (Chen, Guo, Sun and Wang, *J. Comput. Biol.*
21(12) (2014), Section 1). -/
def reducedZigzagStackCount (m n : ℕ) : ℕ :=
  #{D ∈ diagrams n | IsReducedZigzagStack m n D}

end ArcDiagram
