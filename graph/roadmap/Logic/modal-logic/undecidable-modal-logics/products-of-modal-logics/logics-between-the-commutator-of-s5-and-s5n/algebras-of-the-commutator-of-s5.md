# The algebras that validate the commutator of n copies of S5 are the diagonal-free cylindric algebras

Let $n \ge 3$ and let $[\mathbf{S5}, \dots, \mathbf{S5}]$ be the commutator of $n$ copies of $\mathbf{S5}$, as on [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md), with its boxes indexed $\Box_0, \dots, \Box_{n-1}$. An $n$-modal algebra validates every formula of $[\mathbf{S5}, \dots, \mathbf{S5}]$ if and only if it is an $n$-dimensional [diagonal-free cylindric algebra](diagonal-free-cylindric-algebras.md):

$$
\mathrm{Alg}\,[\mathbf{S5}, \dots, \mathbf{S5}] = \mathrm{Df}_n,
$$

where, for a set $L$ of $n$-modal formulas, $\mathrm{Alg}\,L$ is the class of the $n$-modal algebras in which every formula of $L$ is [valid](../../completeness-undecidability/bao-validity.md).

Here $n$-modal algebras are the [Boolean algebras with operators](../../completeness-undecidability/boolean-algebra-with-unary-operators.md) for the modal signature $\{0, \dots, n-1\}$, and $\mathbf{S5}$ is the normal modal logic with the [extra axioms of S5](../../../normal-modal-logics/s5.md).

## Remarks

Kurucz states: "For any normal $n$-modal logic $L$, $\mathrm{Alg}L$ is the class of all $n$-modal algebras validating all formulas of $L$. The class $\mathrm{Alg}[\mathbf{S5}, \mathbf{S5}, \dots, \mathbf{S5}]$ is a class well-known in algebraic logic, it is the class $\mathrm{Df}_n$ of diagonal-free cylindric algebras of dimension $n$ (see [1], [4]). In other words, an $n$-dimensional diagonal-free cylindric algebra is an $n$-modal algebra where (3)–(4) of the previous section hold." (p. 3). There $[\mathbf{S5}, \mathbf{S5}, \dots, \mathbf{S5}]$ is defined as follows: "For each natural number $n > 1$, the well-known (cf. [3]) $n$-modal logic $[\mathbf{S5}, \mathbf{S5}, \dots, \mathbf{S5}]$ is the smallest set of $n$-modal formulas which (1) is closed under the rules of Substitution, Modus Ponens, and Necessitation $A/\Box_i A$, for $i < n$; and contains, for all $i, j < n$, (2) all propositional tautologies and formulas of the form $\Box_i(p \to q) \to (\Box_i p \to \Box_i q)$; (3) the S5-axioms for $\Box_i$: $\Box_i p \to p$, $p \to \Box_i \Diamond_i p$, $\Box_i p \to \Box_i \Box_i p$; (4) $\Box_i \Box_j p \leftrightarrow \Box_j \Box_i p$." (pp. 1–2). This definition has no Church–Rosser axioms $\mathrm{chr}_{ij}$; the page reads it as the commutator of [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md), whose definition includes them.

## Depends on

- [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md)
- [Commutator](../../commutator.md)
- [Diagonal-free cylindric algebras](diagonal-free-cylindric-algebras.md)
- [Modal validity in a Boolean algebra with operators](../../completeness-undecidability/bao-validity.md)
- [Boolean algebra with unary modal operators](../../completeness-undecidability/boolean-algebra-with-unary-operators.md)
- [Extra axioms of S5](../../../normal-modal-logics/s5.md)

## Proof depends on

None.

## Sources

- A. Kurucz, "S5 × S5 × S5 lacks the finite model property", in F. Wolter, H. Wansing, M. de Rijke and M. Zakharyaschev (eds.), *Advances in Modal Logic, Volume 3*, World Scientific, 2002, pp. 321–328; read as the [author's copy](https://kuag19.github.io/homepage/s5nofmp.pdf), 7 pp., which does not carry the volume's page numbers; locators and quotes refer to that copy: Section 1, pp. 1–2 (the logic $[\mathbf{S5}, \mathbf{S5}, \dots, \mathbf{S5}]$), and Section 2, p. 3 ($\mathrm{Alg}\,L$ and $\mathrm{Df}_n$).
