# A chain of products from a point g in a frame with conditions (h) and (p) has a copy whose points g sends to the chain

In a Routley–Meyer frame satisfying the frame conditions of hypothetical syllogism and prefixing, a chain of products that starts at a point $g$ can be replaced by a chain with the same factors whose points are sent by $g$, from the left, to the points of the original chain.

Let $(K, \cdot, N)$ be a [Routley–Meyer frame](../positive-relevant-logics-and-routley-meyer-frames.md), with $x \cdot y \subseteq K$ for $x, y \in K$, products of sets taken pointwise, $X \cdot Y = \bigcup_{x \in X,\, y \in Y} x \cdot y$, and $x \cdot Y = \{x\} \cdot Y$, $X \cdot y = X \cdot \{y\}$. Suppose that for all $x, y, z \in K$

$$
\text{(h)} \quad x \cdot y \subseteq x \cdot (x \cdot y), \qquad \text{(p)} \quad (x \cdot y) \cdot z \subseteq x \cdot (y \cdot z).
$$

Let $n \ge 1$ and let $g, a_1, b_1, \dots, a_n, b_n \in K$ satisfy

$$
g \cdot b_1 \ni a_1, \quad a_1 \cdot b_2 \ni a_2, \quad \dots, \quad a_{n-1} \cdot b_n \ni a_n.
$$

Then there are $a'_1, \dots, a'_n \in K$ such that

$$
g \cdot b_1 \ni a'_1, \quad a'_1 \cdot b_2 \ni a'_2, \quad \dots, \quad a'_{n-1} \cdot b_n \ni a'_n,
$$

and $g \cdot a'_i \ni a_i$ for every $1 \le i \le n$.

## Remarks

The source states: "**Lemma 3.1.** *Let $(K, \cdot, N)$ be a frame satisfying* (h) $x \cdot y \subseteq x \cdot (x \cdot y)$, (p) $(x \cdot y) \cdot z \subseteq x \cdot (y \cdot z)$. *If there are elements $g, a_1, b_1, \dots, a_n, b_n$ in $K$ such that $g \cdot b_1 \ni a_1$, $a_1 \cdot b_2 \ni a_2$, $a_2 \cdot b_3 \ni a_3$, ..., $a_{n-1} \cdot b_n \ni a_n$, then there are elements $a'_1, \dots, a'_n$ such that $g \cdot b_1 \ni a'_1$, $a'_1 \cdot b_2 \ni a'_2$, $a'_2 \cdot b_3 \ni a'_3$, ..., $a'_{n-1} \cdot b_n \ni a'_n$, and for all $1 \le i \le n$, $g \cdot a'_i \ni a_i$.*" (p. 10), with the products of Remark 2.3: "$x \cdot_R y := \{z \mid Rxyz\}$, which lifts to sets $X, Y \subseteq K$ by defining $X \cdot_R Y := \bigcup_{x \in X, y \in Y} x \cdot_R y$, $X \cdot_R y := X \cdot_R \{y\}$, $x \cdot_R Y := \{x\} \cdot_R Y$." (p. 4). It adds: "Remark 3.2. As an interlude, observe that the points in the consequent of the preceding lemma need not be those of the antecedent, that is, we can have $a'_i \neq a_i$." (p. 11).

## Depends on

- [Positive relevant logics and Routley–Meyer frames](../positive-relevant-logics-and-routley-meyer-frames.md)

## Proof depends on

None.

## Sources

- S. B. Knudstorp, "Undecidability in relevant logic", *The Journal of Symbolic Logic*, First View, pp. 1–27, published online 25 November 2026, [doi:10.1017/jsl.2026.10277](https://doi.org/10.1017/jsl.2026.10277); read in the published open-access version, whose page and theorem numbers are used here: Section 2.2, Remark 2.3, p. 4; Section 3, Lemma 3.1 with its proof and Remark 3.2, pp. 10–11. The latest preprint is [arXiv:2605.29880v2](https://arxiv.org/abs/2605.29880v2).
