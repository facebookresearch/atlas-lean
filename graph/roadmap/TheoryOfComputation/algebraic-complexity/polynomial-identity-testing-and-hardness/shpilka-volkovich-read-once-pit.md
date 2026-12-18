# Shpilka–Volkovich: identity testing of read-once formulas

Shpilka and Volkovich gave a deterministic polynomial-time identity test for read-once arithmetic formulas given explicitly, and a quasipolynomial-size explicit hitting set for read-once formulas given as black boxes.

**Theorem (Shpilka–Volkovich, 2015).** A read-once arithmetic formula over a field $F$ is a formula with gates $+$ and $\times$ of fan-in two and leaves labelled by variables or constants, in which every variable labels at most one leaf (affine leaves $\alpha x_i + \beta$ allowed); a preprocessed read-once formula of individual degree at most $d$ is obtained from one by substituting for each $x_i$ a univariate polynomial of degree at most $d$ in $x_i$. Suppose $F$ has sufficiently many elements, as specified in the source (a polynomial in $n$, $d$ and, for sums, $k$).

1. (white box, Theorem 2 with $k = 1$) There is a deterministic algorithm that, given a read-once formula on $n$ variables, decides whether it computes the zero polynomial in time polynomial in its size.
2. (black box, Theorem 3) There is an explicit set $\mathcal{H}_{n,d} \subseteq F^n$ of size $(nd)^{O(\log n)}$, computable in time $(nd)^{O(\log n)}$, such that every nonzero polynomial computed by a preprocessed read-once formula on $n$ variables of individual degree at most $d$ is nonzero at some point of $\mathcal{H}_{n,d}$; for ordinary read-once formulas ($d = 1$) its size is $n^{O(\log n)}$.
3. (black box, Theorem 4) Sums of $k$ preprocessed read-once formulas of depth at most $D$ and individual degree at most $d$ have explicit hitting sets of size $(nd)^{O(D + k)}$.

## Expansion

The black-box construction is a generator: a polynomial map $G : F^{t} \to F^n$, built as a sum of copies of a simple map that sends each coordinate to a Lagrange-interpolation polynomial in one fresh variable times a second fresh variable. Shpilka and Volkovich show that substituting $G$ with $t = O(\log n)$ copies into any nonzero preprocessed read-once formula keeps it nonzero, by induction on the formula structure using partial derivatives and restrictions (read-once formulas are closed under both) and the justification of variables; enumerating $G$ on a grid of size polynomial in $n$ and $d$ in each of its variables gives the hitting set of item 2. For sums of $k$ formulas of depth $D$, the number of copies needed grows with $D$ and $k$, which gives item 3; no depth-free bound for sums is claimed. The white-box test uses the explicit formula structure and checks nonzeroness gate by gate.

Key unstated prerequisites needed before this node is ready for formalization:

- Read-once and preprocessed read-once arithmetic formulas, their partial derivatives and restrictions.
- Generators for polynomial identity testing and the Schwartz–Zippel lemma on grids.
- Hitting sets for black-box identity testing.

## Depends on

- [Deterministic polynomial identity testing](../../randomized-and-quantum-complexity/deterministic-polynomial-identity-testing.md)

## Proof depends on

- [Deterministic polynomial identity testing](../../randomized-and-quantum-complexity/deterministic-polynomial-identity-testing.md)

## Sources

- A. Shpilka and I. Volkovich, "Read-once polynomial identity testing", Computational Complexity 24(3) (2015), 477–532, [doi:10.1007/s00037-015-0105-8](https://doi.org/10.1007/s00037-015-0105-8) (Theorem 2 (white-box identity testing of sums of read-once formulas, used with $k = 1$), Theorem 3 (hitting sets of size $(nd)^{O(\log n)}$ for preprocessed read-once formulas) and Theorem 4 (hitting sets of size $(nd)^{O(D+k)}$ for sums of $k$ formulas of depth $D$)).
