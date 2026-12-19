# Semidirect products with automatic generator actions are Cayley automatic

**Theorem (Kharlampovich, Khoussainov and Miasnikov, as quoted by Miasnikov and Šunić, Theorem 10).** Let $A$ and $B$ have Cayley automatic presentations with respect to finite generating sets $X$ and $Y$, respectively. In such a presentation each element has a unique name in a regular language, and the right-multiplication relation for each generator is regular on pairs of names. Write $L_A$ for the language of names of $A$ and $\psi_A:L_A\to A$ for its naming bijection. Let $\tau:B\to\operatorname{Aut}(A)$ be a homomorphism to the automorphism group of $A$. Suppose that for every $y\in Y$ the relation

$$
\{(u,v)\in L_A^2:\psi_A(v)=\tau(y)(\psi_A(u))\}
$$

is regular in that same presentation of $A$. Then the semidirect product $A\rtimes_\tau B$ is Cayley automatic. Regularity of a relation here means that a finite automaton recognizes the paired words after padding the shorter word on the right.

## Depends on

- [Group](../../../group-basics/group.md)

## Sources

- A. Miasnikov and Z. Šunić, “Cayley graph automatic groups are not necessarily Cayley graph biautomatic”, LATA 2012, Lecture Notes in Computer Science 7183 (2012), 401–407, https://doi.org/10.1007/978-3-642-28332-1_34. Read in [arXiv:1108.2759v1](https://arxiv.org/pdf/1108.2759v1), §2, p. 3 (regular relations and Definition 1), p. 4 (Theorem 10, quoting Theorem 10.3 of Kharlampovich–Khoussainov–Miasnikov, and the definition of automatic automorphisms).
