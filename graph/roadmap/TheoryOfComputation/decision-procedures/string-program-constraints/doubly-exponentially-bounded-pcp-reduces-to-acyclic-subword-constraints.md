# Doubly exponentially bounded PCP reduces to acyclic subword constraints

There is a polynomial-time transformation from an instance $P$ of [doubly exponentially bounded PCP](doubly-exponentially-bounded-pcp-is-2nexptime-complete.md) to an [acyclic subword-order string constraint](acyclic-subword-order-constraints-with-transducers.md) $C_P$ with context-free memberships such that $C_P$ is satisfiable if and only if $P$ is a yes-instance.

The construction has variables $x_0,x_1,x_2,x_f,x_g$. For each $i\in\{1,\ldots,\ell\}$, an erasing transducer $T_i$ has the input automaton $A_i$ from the doubly exponential length construction and emits $\varepsilon$ on every transition. Its relational constraints are

$$
x_0\preceq T_i(x_1),\qquad x_0\preceq T_i(x_2)
\quad(1\leq i\leq\ell),
$$

and

$$
x_1\preceq x_f,\qquad x_f\preceq x_g,\qquad x_g\preceq x_2.
$$

Here each displayed relation has a singleton right-hand multiset, with the identity transducer understood in the last three. The dependency edges therefore run from $x_0$ to $x_1$ and $x_2$, and along $x_1\to x_f\to x_g\to x_2$, so the constraint is acyclic and uses no genuine shuffle. The membership automata make $x_1$ and $x_2$ have equal, doubly exponentially fixed length and place $x_f$ and $x_g$ in the padded languages encoding $f$ and $g$; the subword chain then forces all four values to be equal exactly when the PCP instance has a solution.

The displayed index range in Section 4.4 of both cited versions reads $1<i<\ell$ for the first two families. The same paragraph states that there are $2\ell+3$ relational constraints and that the multiplicities of $x_1$ and $x_2$ are $\ell$, and the proof uses $\bigcap_{i=1}^{\ell}L(A_i)$. Thus the construction above uses the range $1\leq i\leq\ell$ required by the source's count and proof.

## Depends on

- [Acyclic subword-order constraints with rational transducers](acyclic-subword-order-constraints-with-transducers.md)
- [Doubly exponentially bounded PCP is 2NEXPTIME-complete](doubly-exponentially-bounded-pcp-is-2nexptime-complete.md)

## Proof depends on

- [A pushdown automaton and small finite automata enforce doubly exponential length](one-pda-and-small-dfas-enforce-doubly-exponential-length.md)

## Sources

- C. Aiswarya, S. Mal and P. Saivasan, "Satisfiability of context-free string constraints with subword-ordering and transducers", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 5, 2024, doi:[10.4230/LIPIcs.STACS.2024.5](https://doi.org/10.4230/LIPIcs.STACS.2024.5): Sections 4.2–4.4, especially Claims 12–16 and the paragraph after Claim 16; full version arXiv:2401.07996v1, <https://arxiv.org/abs/2401.07996v1>, Section 4.4, Claim 19 and its proof.
