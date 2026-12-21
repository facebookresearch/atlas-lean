# Commutative action lattices

An action lattice is a lattice-ordered monoid with least element, two residuals and a Kleene star; it is commutative when its product is.

An *action lattice* is a structure $(\mathcal{A}; \preceq, \cdot, \mathbf{0}, \mathbf{1}, \multimap, /, \vee, \wedge, {}^*)$ such that:

1. $\preceq$ is a partial order on $\mathcal{A}$;
2. $\mathbf{0}$ is the least element: $\mathbf{0} \preceq a$ for every $a \in \mathcal{A}$;
3. $(\mathcal{A}; \cdot, \mathbf{1})$ is a monoid;
4. $\multimap$ and $/$ are the residuals of $\cdot$ with respect to $\preceq$: for all $a, b, c \in \mathcal{A}$,

    $$
    b \preceq a \multimap c \iff a \cdot b \preceq c \iff a \preceq c / b;
    $$

5. $(\mathcal{A}; \preceq, \vee, \wedge)$ is a lattice;
6. for each $a \in \mathcal{A}$, $a^*$ is the least element, with respect to $\preceq$, of the set $\{ b \in \mathcal{A} \mid \mathbf{1} \preceq b \text{ and } a \cdot b \preceq b \}$.

The action lattice is *commutative* when $a \cdot b = b \cdot a$ for all $a, b \in \mathcal{A}$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source writes the second residual $c / b$ as a mirrored $\multimap$.

The source's claims beyond the statement above. The source takes commutativity from Pratt's notion of a commutative action algebra, an action algebra whose product satisfies $ab = ba$ (Section 1, pp. 2–3, citing V. Pratt, *Action logic and pure induction*, JELIA 1990, LNAI 478, 1991), and it writes $\mathbf{CommACT}$ and $\mathbf{CommACT}_\omega$ for the commutative counterparts of $\mathbf{ACT}$ and $\mathbf{ACT}_\omega$ (p. 3).

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 1, Definition of action lattice, p. 1, and pp. 2–3.
