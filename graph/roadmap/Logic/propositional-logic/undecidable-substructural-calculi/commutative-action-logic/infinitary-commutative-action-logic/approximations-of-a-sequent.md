# Approximations of a sequent

The $n$-th approximation of a sequent replaces each negative occurrence of a starred formula $A^*$ by the finite join $\mathbf{1} \vee A \vee \cdots \vee A^n$ of its first powers.

For each $n \in \mathbb{N}$, maps $N_n$ and $P_n$ from formulas of [$\mathbf{CommACT}_\omega$](../infinitary-commutative-action-logic-calculus.md) to formulas are defined by joint recursion:

$$
N_n(\alpha) = P_n(\alpha) = \alpha \quad (\alpha \in \mathrm{Var} \cup \{\mathbf{0}, \mathbf{1}\}),
$$

$$
N_n(A \multimap B) = P_n(A) \multimap N_n(B), \qquad P_n(A \multimap B) = N_n(A) \multimap P_n(B),
$$

$$
N_n(A \circ B) = N_n(A) \circ N_n(B), \qquad P_n(A \circ B) = P_n(A) \circ P_n(B) \qquad (\circ \in \{\cdot, \vee, \wedge\}),
$$

$$
N_n(A^*) = \mathbf{1} \vee N_n(A) \vee (N_n(A))^2 \vee \cdots \vee (N_n(A))^n, \qquad P_n(A^*) = (P_n(A))^*,
$$

where $(N_n(A))^j$ is the product of $j$ copies of $N_n(A)$. The *$n$-th approximation* of the sequent $A_1, \ldots, A_m \vdash B$ is the sequent $N_n(A_1), \ldots, N_n(A_m) \vdash P_n(B)$.

The page assumes that the products $(N_n(A))^j$ and the join defining $N_n(A^*)$ are bracketed to the left.

## Depends on

- [The infinitary calculus CommACTω](../infinitary-commutative-action-logic-calculus.md)

## Proof depends on

None.

## Remarks

"Informally, we replace each negative occurrence of $A^*$ with $A^{\le n} = \mathbf{1} \vee A \vee A^2 \vee \ldots \vee A^n$." and "(In Palka's notation, $N$ and $P$ are inverted.)" (Section 2.2, p. 6), referring to E. Palka, "An infinitary sequent system for the equational theory of *-continuous action lattices", *Fundamenta Informaticae* 78(2):295–309, 2007. The source writes the powers and the join without brackets; the page adds the bracketing above.

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 2.2, p. 6.
