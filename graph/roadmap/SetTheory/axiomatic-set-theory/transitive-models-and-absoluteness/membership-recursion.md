# Membership recursion on a set in ZF

Fix a formula $\varphi(y,g,z,\vec p)$ in the language of set theory, with $\vec p$ listing its
other free variables. ZF proves the following for every set $N$ and every choice of set
parameters $\vec p$. For $y \in N$ put $P_y = y \cap N$. Suppose that for each $y \in N$ and
each function $g$ with domain $P_y$ there is at most one set $z$ satisfying
$\varphi(y,g,z,\vec p)$. The values of $g$ may be arbitrary sets.

Identify a function with its set of ordered pairs and write $f \upharpoonright A$ for the
restriction of a function $f$ to a subset $A$ of its domain. A *solution* is a function $f$ with
domain $D \subseteq N$ such that for every $y \in D$,

$$P_y \subseteq D \quad\text{and}\quad \varphi(y,f \upharpoonright P_y,f(y),\vec p).$$

There is a greatest solution under inclusion of graphs. If every $y \in N$ and every function $g$
with domain $P_y$ admit a set $z$ satisfying $\varphi(y,g,z,\vec p)$, then there is a unique
solution with domain $N$. For $N = \emptyset$ this is the empty function.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
- [Ordered pair of sets](../ordered-pair.md)

## Proof depends on

- [Foundation is equivalent to ∈-induction over ZF without Foundation](../zermelo-fraenkel-axioms/foundation-equivalent-to-epsilon-induction.md)

## Expansion

The restriction and one-point extension laws for function graphs in ZF, and the existence of a
set graph for every function defined by a formula on a set.

## Sources

The recursion theorem is derived here. The conventions for the language, axioms and ordered pairs
are those of ATLAS, [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
and [Ordered pair of sets](../ordered-pair.md).
