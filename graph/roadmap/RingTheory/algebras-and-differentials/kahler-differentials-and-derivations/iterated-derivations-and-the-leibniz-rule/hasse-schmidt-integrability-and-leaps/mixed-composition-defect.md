# The mixed composition defect of a Hasse–Schmidt derivation

Let $k$ be a commutative ring, $R$ a commutative $k$-algebra, and $D=(D_r)_{r\ge 0}$ an infinite Hasse–Schmidt $k$-derivation of $R$. Write $D(t)=\sum_{r\ge 0}D_r t^r$ for its series of $k$-linear endomorphisms of $R$. The series variable commutes with the coefficients, and series multiplication uses composition of endomorphisms, with the rightmost map acting first. Let $D^*(t)$ be the inverse series for this multiplication.

For two commuting formal variables $u,v$, define the mixed composition defect of $D$ by

$$
G^D(u,v)=D(u+v)\circ\bigl(D(u)\circ D(v)\bigr)^{-1}=D(u+v)\circ D^*(v)\circ D^*(u).
$$

For nonnegative integers $i,j$, the map $G^D_{i,j}\colon R\to R$ is the coefficient of $u^iv^j$ in this series. The order of the inverse factors matters because endomorphism composition need not commute.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Series maps and the group law for higher derivations](composition.md)

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), *Journal of Pure and Applied Algebra* 224 (2020), article 106209. In arXiv:1901.03580v1, see §1.3, Notation 1.37, p. 9, and Notation 1.43 and Lemma 1.44, p. 10; §1.4, Notation 1.46, p. 10, defines $G^D$.
