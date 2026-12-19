# The one-counter alternative for regularity

Fix the $\Sigma^1_2$-complete set $U_2\subseteq\mathbb N$ of Finkel’s Notation 2.10. For $j\in\mathbb N$, let $\mathcal C_j$ be the nondeterministic real-time Büchi one-counter automaton of index $j$ over $\Omega=\{a,b,E,A,B,F,0\}$, and let $L(\mathcal C_j)\subseteq\Omega^\omega$ be its accepted language.

There is a total computable injection $r:\mathbb N\to\mathbb N$ such that for every $z\in\mathbb N$:

- If $z\notin U_2$, then $L(\mathcal C_{r(z)})=\Omega^\omega$.
- If $z\in U_2$, then no nondeterministic Turing machine over $\Omega$ with $1'$-acceptance recognizes $\Omega^\omega\setminus L(\mathcal C_{r(z)})$.

## Depends on

- [Real-time Büchi one-counter automata](../real-time-buchi-one-counter-automata.md)
- [Turing machine acceptance of type $1'$](one-prime-acceptance.md)
- [Analytical hierarchy and completeness under 1-reductions](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [The Castro–Cucker alternative for Turing machines](turing-machine-alternative.md)
- [Coding Turing machine languages by counter automata](padded-counter-simulations.md)

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://www.numdam.org/item/ITA_2009__43_2_339_0.pdf), *RAIRO – Theoretical Informatics and Applications* **43** (2009), 339–364, pp. 351–352, proof of Theorem 3.17, the two cases for $r=H\circ\varphi$.
