# Interpreting the ideal lattice by inclusion of traces

Fix a super pr-sparse set $A$ of degree $a$, and use $a$ as a parameter in $\mathbf C_m^{\mathrm{pr}}$. Section 4 specifies the domain $x\leq a$ and compares two codes in it by

$$
x\preceq_a y\quad\Longleftrightarrow\quad
\forall z\,\bigl[(\exists w\;(z\vee w=a\ \land\ z\wedge w=0))\ \Longrightarrow\ (z\leq x\ \Longrightarrow\ z\leq y)\bigr].
$$

Here $z,w$ range over degrees and $z\wedge w=0$ says that their only common lower bound is $0$. Thus the comparison is inclusion between the traces $I_x=\{z\in B(a):z\leq x\}$. Codes are identified by mutual comparison, that is, equality of traces, not equality of the coding degrees.

To complete the interpretation, show that every code gives an ideal with a $\Sigma^0_2$ index set in the specified presentation, and that every such ideal is a trace. In the first direction the trace must contain zero, be downward closed and join closed; its index condition concerns the existence of a primitive recursive reduction correct at every input. The other direction is the ideal-coding step. Together the two directions identify the quotient order with $\mathcal I(B(a))$ under inclusion.

## Depends on

- [Super pr-sparse sets](super-pr-sparseness.md)
- [Complemented degrees below a degree](complemented-cone.md)
- [The lattice of arithmetical ideals of a Boolean presentation](ideal-lattice.md)
- [Is Interpretation](../../../Logic/not-yet-classified/part-03/bi-interpretation/is-interpretation.md)

## Proof depends on

- [Presenting the complemented degrees by sparse slices](presenting-complemented-degrees.md)
- [Coding ideals by degrees below the sparse degree](coding-ideals.md)

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, [“Undecidability of the degree structure of primitive recursive $m$-reducibility”](https://doi.org/10.1093/logcom/exae074), *Journal of Logic and Computation* **35**(4), exae074 (2025); numbering in [arXiv:2311.15253v1](https://arxiv.org/abs/2311.15253v1), “A note on the degree structure of primitive recursive $m$-reducibility”, §§2 and 4, the domain and order formulas after Lemma 4.1.
- A. Nies, [“Intervals of the lattice of computably enumerable sets and effective Boolean algebras”](https://doi.org/10.1112/S0024609397003548), *Bulletin of the London Mathematical Society* **29**(6), 683–692 (1997), [author’s copy](https://www.cs.auckland.ac.nz/~nies/papers_till_09/NiesIntervalsCEsets.pdf), p. 685, (3)–(4), for ambiguous ideal codes and the converse in the analogous lattice-of-sets interpretation.
