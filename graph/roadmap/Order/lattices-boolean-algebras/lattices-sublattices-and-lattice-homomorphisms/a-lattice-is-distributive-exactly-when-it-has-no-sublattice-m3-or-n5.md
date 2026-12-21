# A lattice is distributive exactly when it has no sublattice $M_3$ or $N_5$

Let $M_3$ be the five-element lattice $\{0, a, b, c, 1\}$ in which $a, b, c$ are pairwise incomparable, with $x \wedge y = 0$ and $x \vee y = 1$ for any two distinct $x, y \in \{a, b, c\}$, and let $N_5$ be the five-element lattice $\{0, a, b, c, 1\}$ with $0 < a < b < 1$ and $0 < c < 1$, where $c$ is incomparable to $a$ and to $b$, so that $a \wedge c = b \wedge c = 0$ and $a \vee c = b \vee c = 1$.

A lattice $L$ is not distributive if and only if $M_3$ or $N_5$ embeds into $L$, that is, $L$ has a sublattice isomorphic to $M_3$ or to $N_5$.

Also, $L$ is not modular if and only if $N_5$ embeds into $L$.

## Depends on

None beyond the lattice axioms.

## Proof depends on

- [Modular lattice](../ideals-galois-connections-and-modular-lattices/modularity-of-a-lattice/modular-lattice.md)

*Neither $M_3$ nor $N_5$ is distributive.* In both, $a \vee (b \wedge c) = a \vee 0 = a$, while $(a \vee b) \wedge (a \vee c) = 1 \wedge 1 = 1$ in $M_3$ and $= b \wedge 1 = b$ in $N_5$. In $N_5$, also $a \le b$ but $a \vee (b \wedge c) = a \ne b = b \wedge (a \vee c)$, so $N_5$ is not modular. A sublattice has the operations of $L$, so a lattice with a sublattice isomorphic to $M_3$ or $N_5$ is not distributive, and one with a sublattice isomorphic to $N_5$ is not modular.

*A nonmodular lattice contains $N_5$.* In every lattice $x \le y$ implies $x \vee (y \wedge z) \le y \wedge (x \vee z)$. Suppose that $a \le b$ but $a_1 = a \vee (b \wedge c) < b_1 = b \wedge (a \vee c)$. Then $c \wedge b_1 = c \wedge b$ and $c \vee a_1 = c \vee a$. As $c \wedge b \le a_1 \le b_1$, also $c \wedge a_1 = c \wedge b$, and dually $c \vee b_1 = c \vee a$. The element $c$ is comparable to neither $a_1$ nor $b_1$. If $c \le b_1$, then $c = c \wedge b_1 = c \wedge b \le a_1$, so $c \vee a_1 = a_1$, against $c \vee a_1 = c \vee a \ge b_1 > a_1$. If $c \ge a_1$, then $c = c \vee a_1 = c \vee a \ge b_1$, so $c \wedge b_1 = b_1$, against $c \wedge b_1 = c \wedge b \le a_1 < b_1$. The cases $c \le a_1$ and $c \ge b_1$ reduce to these. Hence $c \wedge b \ne a_1$ and $c \vee a \ne b_1$, and the five elements $c \wedge b < a_1 < b_1 < c \vee a$ and $c$ are distinct, with $c \wedge a_1 = c \wedge b_1 = c \wedge b$ and $c \vee a_1 = c \vee b_1 = c \vee a$: a copy of $N_5$.

*A modular nondistributive lattice contains $M_3$.* Let $L$ be [modular](../ideals-galois-connections-and-modular-lattices/modularity-of-a-lattice/modular-lattice.md) and not distributive. Every lattice satisfies $(a \wedge b) \vee (a \wedge c) \le a \wedge (b \vee c)$, so there are $a, b, c$ with $(a \wedge b) \vee (a \wedge c) < a \wedge (b \vee c)$. Put

$$d = (a \wedge b) \vee (a \wedge c) \vee (b \wedge c), \qquad e = (a \vee b) \wedge (a \vee c) \wedge (b \vee c),$$

$$a_1 = (a \wedge e) \vee d, \qquad b_1 = (b \wedge e) \vee d, \qquad c_1 = (c \wedge e) \vee d.$$

Then $d \le a_1, b_1, c_1 \le e$. Also $a \wedge e = a \wedge (b \vee c)$ and, by modularity, $a \wedge d = (a \wedge b) \vee (a \wedge c)$, so $d < e$. Using modularity at each step marked (M),

$$\begin{aligned} a_1 \wedge b_1 &= ((a \wedge e) \vee d) \wedge ((b \wedge e) \vee d) = ((a \wedge e) \wedge ((b \wedge e) \vee d)) \vee d && \text{(M)} \\ &= ((a \wedge e) \wedge ((b \vee d) \wedge e)) \vee d = ((a \wedge e) \wedge (b \vee d)) \vee d && \text{(M)} \\ &= (a \wedge (b \vee c) \wedge (b \vee (a \wedge c))) \vee d = (a \wedge (b \vee ((b \vee c) \wedge (a \wedge c)))) \vee d && \text{(M)} \\ &= (a \wedge (b \vee (a \wedge c))) \vee d = (a \wedge c) \vee (b \wedge a) \vee d = d, && \text{(M)} \end{aligned}$$

and in the same way the meet of any two of $a_1, b_1, c_1$ is $d$ and, dually, their join is $e$. As $d < e$, the five elements $d, a_1, b_1, c_1, e$ are distinct, and they form a copy of $M_3$.

*Conclusion.* If $L$ is not distributive and contains no copy of $N_5$, it is modular by the second step and contains $M_3$ by the third.

## Sources

- Stanley Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer, 1981, Chapter I, §3, Theorem 3.5 (Dedekind) and Theorem 3.6 (Birkhoff) with their proofs, where $M_3$ is called $M_5$; read in the authors' freely available Millennium edition. <https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra.pdf>
