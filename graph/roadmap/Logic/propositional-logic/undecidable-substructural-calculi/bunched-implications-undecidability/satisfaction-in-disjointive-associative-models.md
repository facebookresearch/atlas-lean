# Satisfaction and refutation in disjointive associative models

Satisfaction of a formula built with meet, join, negation and the two divisions is defined at the points of a disjointive associative model, by reading negation through the frame's disjointive operation and the divisions through its composition; a model or frame refutes a formula when some point fails to satisfy it.

The formulas of the language $\{\wedge, \vee, \neg, \backslash, /\}$ are built from the propositional letters $p \in P$ by $\neg\varphi$, $\varphi \wedge \psi$, $\varphi \vee \psi$, $\varphi \backslash \psi$ and $\psi / \varphi$. Let $\mathfrak M = (S, \circ, N, V)$ be a [disjointive associative model](disjointive-associative-frames.md). The *satisfaction set* $\|\varphi\| = \|\varphi\|_{\mathfrak M} \subseteq S$ of a formula $\varphi$ is defined by recursion on $\varphi$:

$$
\|p\| = V(p), \qquad \|\neg\varphi\| = N(\|\varphi\|), \qquad \|\varphi \wedge \psi\| = \|\varphi\| \cap \|\psi\|, \qquad \|\varphi \vee \psi\| = \|\varphi\| \cup \|\psi\|,
$$

$$
\|\varphi \backslash \psi\| = \{s \in S : \|\varphi\| \circ s \subseteq \|\psi\|\}, \qquad \|\psi / \varphi\| = \{s \in S : s \circ \|\varphi\| \subseteq \|\psi\|\}.
$$

A point $s \in S$ *satisfies* $\varphi$, written $\mathfrak M, s \Vdash \varphi$, when $s \in \|\varphi\|$. Pointwise, $s \Vdash \varphi \backslash \psi$ exactly when, for all $x, z \in S$ with $x \Vdash \varphi$ and $z \in x \circ s$, $z \Vdash \psi$; and $s \Vdash \psi / \varphi$ exactly when, for all $y, z \in S$ with $y \Vdash \varphi$ and $z \in s \circ y$, $z \Vdash \psi$. Since $N$ is disjointive, $s \Vdash \neg\varphi$ implies $s \not\Vdash \varphi$.

The model $\mathfrak M$ *refutes* $\varphi$ when $\|\varphi\|_{\mathfrak M} \ne S$, that is, when some $s \in S$ has $\mathfrak M, s \not\Vdash \varphi$. A frame $\mathfrak F$ refutes $\varphi$ when some model $(\mathfrak F, V)$ on it refutes $\varphi$.

## Remarks

The source defines: "For models $\mathfrak M = (S, \circ, N, V)$ and formulas $\varphi$ of the language $\{\wedge, \vee, \neg, \backslash, /\}$, we define the satisfaction set of $\varphi$ (w.r.t. $\mathfrak M$), written $\|\varphi\|_{\mathfrak M}$ or just $\|\varphi\|$, recursively as follows." (Definition 16, p. 46:7), followed by the clauses displayed above and their pointwise form, and "A model $\mathfrak M$ is said to refute a formula $\varphi$ or that $\varphi$ fails in $\mathfrak M$, written $\mathfrak M \nvDash \varphi$, if $\|\varphi\|_{\mathfrak M} \ne S$, i.e., if there is $s \in S$ such that $\mathfrak M, s \nVdash \varphi$. We say that a frame $\mathfrak F$ refutes a formula $\varphi$, or that $\varphi$ fails in $\mathfrak F$, and we write $\mathfrak F \nvDash \varphi$, if there is a valuation $V$ such that $(\mathfrak F, V) \nvDash \varphi$." and "Take note that the definition of negation in terms of a disjointive operation precisely ensures that $\mathfrak M, s \Vdash \neg\varphi$ implies $\mathfrak M, s \nVdash \varphi$." (p. 46:8).

## Depends on

- [Disjointive associative frames and models](disjointive-associative-frames.md)

## Proof depends on

None.

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 3, Definition 16 and the paragraph after it (pp. 46:7–46:8).
