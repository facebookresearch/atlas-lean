# Yao–Håstad oracle separation of $\mathrm{PH}$ and $\mathrm{PSPACE}$

There exists an oracle $A \subseteq \{0,1\}^*$ such that the relativized polynomial-time hierarchy is strictly contained in relativized polynomial space:

$$
\mathrm{PH}^A \subsetneq \mathrm{PSPACE}^A,
$$

witnessed by the unary parity language

$$
L(A) = \{1^n : n \in \mathbb{N},\; |A \cap \{0,1\}^n| \text{ is odd}\},
$$

which satisfies $L(A) \in \mathrm{PSPACE}^A$ and $L(A) \notin \mathrm{PH}^A$.

## Depends on

- [Alternating oracle machines, relativized polynomial hierarchy, and weak oracle machines](alternating-oracle-machines-and-relativized-ph.md)

## Proof depends on

- [Relativized polynomial hierarchy is contained in relativized PSPACE](relativized-ph-subset-pspace.md)
- [The unary oracle parity language belongs to relativized PSPACE](oracle-parity-language-in-relativized-pspace.md)
- [Every relativized $\Sigma_i^{p,A}$ language is accepted by a $\Sigma_{i+2}^{p,A}$ weak oracle machine](weak-oracle-machine-simulation-of-relativized-sigma-i.md)
- [Small-depth circuit simulation of a weak alternating oracle machine](weak-oracle-machine-to-small-depth-circuit.md)
- [Depth-d circuit size of parity](../../../circuit-complexity/lower-bounds-for-restricted-circuits/lower-bounds-for-ac0-circuits/depth-d-circuit-size-of-parity.md)

## Sources

- Johan Håstad, [*Computational Limitations for Small-Depth Circuits*](https://people.kth.se/~johanh/thesis.pdf), author's book manuscript based on his 1986 MIT Ph.D. thesis, §7.2, Theorem 7.3 and its proof, printed pp. 55–57 (applying Theorem 5.1, printed p. 35); published as *Computational Limitations of Small-Depth Circuits*, MIT Press, 1987 (not read; unverified).
- M. Furst, J. Saxe and M. Sipser, "Parity, circuits, and the polynomial-time hierarchy", *Proceedings of the 22nd Annual IEEE Symposium on Foundations of Computer Science (FOCS)*, pp. 260–270, 1981 (not read; unverified), cited in Håstad §1.4, printed p. 8, and §7.2, Theorem 7.3, printed p. 55, for showing that sufficiently strong constant-depth circuit lower bounds for parity imply an oracle separating $\mathrm{PSPACE}$ from $\mathrm{PH}$.
- A. C.-C. Yao, "Separating the polynomial-time hierarchy by oracles", *Proceedings of the 26th Annual IEEE Symposium on Foundations of Computer Science (FOCS)*, pp. 1–10, 1985, [https://doi.org/10.1109/SFCS.1985.49](https://doi.org/10.1109/SFCS.1985.49) (not read; unverified), cited in Håstad §1.4, printed p. 8, and §7.2, Theorem 7.3, printed p. 55, for the first oracle $A$ with $\mathrm{PSPACE}^A \ne \mathrm{PH}^A$.
