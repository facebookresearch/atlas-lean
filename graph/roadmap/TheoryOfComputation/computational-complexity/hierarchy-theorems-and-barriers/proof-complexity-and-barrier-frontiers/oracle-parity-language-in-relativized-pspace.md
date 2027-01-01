# The unary oracle parity language belongs to relativized PSPACE

For every oracle $A \subseteq \{0,1\}^*$, define the unary parity language

$$
L(A) = \{1^n : n \in \mathbb{N},\; |A \cap \{0,1\}^n| \text{ is odd}\}.
$$

Then $L(A) \in \mathrm{PSPACE}^A$ for every oracle $A \subseteq \{0,1\}^*$.

## Depends on

- [Alternating oracle machines, relativized polynomial hierarchy, and weak oracle machines](alternating-oracle-machines-and-relativized-ph.md)

## Proof depends on

None.

## Sources

- Johan Håstad, [*Computational Limitations for Small-Depth Circuits*](https://people.kth.se/~johanh/thesis.pdf), author's book manuscript based on his 1986 MIT Ph.D. thesis, §7.2, proof of Theorem 7.3, printed p. 55; published as *Computational Limitations of Small-Depth Circuits*, MIT Press, 1987 (not read; unverified).
