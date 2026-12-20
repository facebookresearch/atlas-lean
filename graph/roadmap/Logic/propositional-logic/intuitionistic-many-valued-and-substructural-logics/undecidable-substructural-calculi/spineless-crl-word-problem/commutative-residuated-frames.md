# Commutative residuated frames and Galois algebras

A *commutative residuated frame* is a structure $\mathbf{W} = (W, W', N, \cdot, 1)$ where $(W, \cdot, 1)$ is a commutative monoid, $W'$ is a set, and $N \subseteq W \times W'$ is a binary relation (the *Galois relation*) that is *nuclear* in the sense that there exists a map $\mathbin{/\!/} : W' \times W \to W'$ satisfying

$$
\forall x, y \in W,\; \forall z \in W',\quad x \cdot y \mathrel{N} z \iff x \mathrel{N} (z \mathbin{/\!/} y).
$$

**Galois connection and closure operator.** For $X \subseteq W$, $x \in W$, $Y \subseteq W'$, and $y \in W'$, write $X \mathrel{N} y$ when $x \mathrel{N} y$ for all $x \in X$, and $x \mathrel{N} Y$ when $x \mathrel{N} y$ for all $y \in Y$. The induced maps $({}^\triangleright, {}^\triangleleft)$ between the powersets $\mathcal{P}(W)$ and $\mathcal{P}(W')$ are

$$
X^\triangleright := \{y \in W' : X \mathrel{N} y\}, \qquad Y^\triangleleft := \{x \in W : x \mathrel{N} Y\}.
$$

The associated closure operator on $\mathcal{P}(W)$ is $\gamma(X) := X^{\triangleright\triangleleft}$, with $\gamma(x) := \gamma(\{x\})$ for $x \in W$ and $\mathcal{P}(W)_\gamma := \{\gamma(X) : X \subseteq W\}$.

**Galois algebra.** The *Galois algebra* of $\mathbf{W}$ is the structure $\mathbf{W}^+ := (\mathcal{P}(W)_\gamma, \cap, \cup_\gamma, \cdot_\gamma, \to, \gamma(1))$ where, for $X, Y \in \mathcal{P}(W)_\gamma$,

$$
X \cup_\gamma Y := \gamma(X \cup Y), \qquad X \cdot_\gamma Y := \gamma(X \cdot Y), \qquad X \to Y := \{z \in W : X \cdot \{z\} \subseteq Y\},
$$

with $X \cdot Y := \{x \cdot y : x \in X,\; y \in Y\}$.

**Simple-equation frame condition.** Let $[D] : x_1 \cdots x_n \leq \bigvee_{d \in D} x_1^{d(1)} \cdots x_n^{d(n)}$ be an $n$-variable [simple equation](../simple-and-spineless-equations-over.md) with $D = \{d_1, \dots, d_m\} \subseteq \mathbb{N}^n$. Writing $\mathbf{u}_n^a := u_1^{a(1)} \cdots u_n^{a(n)}$ and $\mathbf{u}_n^{\mathbf{1}} := u_1 \cdots u_n$ for $\mathbf{u}_n = (u_1, \dots, u_n) \in W^n$ and $a \in \mathbb{N}^n$, the frame $\mathbf{W}$ satisfies the rule $(D)$, written $\mathbf{W} \models (D)$, if for all $\mathbf{u}_n \in W^n$ and all $v \in W'$,

$$
\bigl(\forall d \in D,\; \mathbf{u}_n^d \mathrel{N} v\bigr) \implies \mathbf{u}_n^{\mathbf{1}} \mathrel{N} v.
$$

## Remarks

The source's claims beyond the statement above. In Galatos and Jipsen (Section 2, p. 5), general residuated frames allow a non-commutative ternary relation $\circ \subseteq W^3$ and two ternary division relations $\backslash\!\!\backslash \subseteq W \times W' \times W'$ and $/\!/ \subseteq W' \times W \times W'$. When $(W, \cdot, 1)$ is a commutative monoid and $\mathbin{/\!/}$ is a single-valued function $W' \times W \to W'$, left and right nuclearity coincide and yield the specialization used in Galatos and St. John (Section 4 of arXiv:2005.00645v1).

## Depends on

- [Simple and spineless equations over commutative residuated lattices](../simple-and-spineless-equations-over.md)

## Proof depends on

None.

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46 (not read; unverified); read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Section 4 and Section 5 of arXiv:2005.00645v1.
- Nikolaos Galatos and Peter Jipsen, "Residuated frames with applications to decidability", *Transactions of the American Mathematical Society* 365(3):1219–1249, 2013, doi:10.1090/S0002-9947-2012-05573-5; read as the electronically published version (<https://math.chapman.edu/~jipsen/summerschool/Galatos%20Jipsen%202013%20Residuated%20Frames%20with%20Applications.pdf>, 31 pp.): Section 1 (pp. 3–4), Section 2 (p. 5), and Section 3 (p. 14).
