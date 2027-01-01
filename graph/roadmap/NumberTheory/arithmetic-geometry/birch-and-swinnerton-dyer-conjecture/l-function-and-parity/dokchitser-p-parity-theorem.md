# Dokchitser–Dokchitser p-parity theorem for elliptic curves over Q

For every elliptic curve $E$ over $\mathbb{Q}$ and every prime $p$, the parity of the $\mathbb{Z}_p$-corank $r_p(E/\mathbb{Q})$ of the $p^\infty$-Selmer group equals the global root number $w(E)$.

Let $E$ be an elliptic curve over $\mathbb{Q}$ and let $p$ be a rational prime. Define the $p^\infty$-Selmer group $\operatorname{Sel}_{p^\infty}(E/\mathbb{Q})$ as the direct limit $\varinjlim_n \operatorname{Sel}^{(p^n)}(E/\mathbb{Q})$, and let

$$
r_p(E/\mathbb{Q}) = \operatorname{rk}_{\mathbb{Z}_p} \operatorname{Hom}_{\mathbb{Z}_p}\bigl(\operatorname{Sel}_{p^\infty}(E/\mathbb{Q}), \mathbb{Q}_p/\mathbb{Z}_p\bigr)
$$

be its $\mathbb{Z}_p$-corank (so $r_p(E/\mathbb{Q}) = \operatorname{rk} E(\mathbb{Q}) + s_p$, where $(\mathbb{Q}_p/\mathbb{Z}_p)^{s_p}$ is the maximal divisible subgroup of $\text{Ш}(E/\mathbb{Q})[p^\infty]$). Then

$$
(-1)^{r_p(E/\mathbb{Q})} = w(E).
$$

In particular, if $\text{Ш}(E/\mathbb{Q})[p^\infty]$ is finite for at least one prime $p$, then the parity conjecture $(-1)^{\operatorname{rk} E(\mathbb{Q})} = w(E)$ holds for $E$.

## Expansion

Decompose the proof following Dokchitser–Dokchitser (2010, Theorem 1.4):

- Brauer relations in finite Galois groups and regulator constants of rational representations (Dokchitser–Dokchitser §2);
- parity of $p^\infty$-Selmer coranks under quadratic and dihedral twists via comparison of BSD quotients modulo squares using isogeny invariance and local Tamagawa/period ratios (§§3–5);
- reduction to base cases of known $p$-parity (ordinary / potentially ordinary primes via Nekovář's Selmer-complex parity theorem and Monsky's $2$-parity and Kim's supersingular $p$-parity inputs);
- compatibility of the local parity factors with the global root number product $w(E) = \prod_v w_v(E)$.

## Depends on

- [Selmer Group](../../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/the-selmer-group-of-an-elliptic-curve/selmer-group.md), for the $p^n$-Selmer groups forming $\operatorname{Sel}_{p^\infty}(E/\mathbb{Q})$
- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for the global root number $w(E)$
- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for the Mordell–Weil rank inside $r_p(E/\mathbb{Q})$
- [The Shafarevich–Tate group of an elliptic curve over a number field](../../cassels-tate-pairing/elliptic-tate-shafarevich.md), for $\text{Ш}(E/\mathbb{Q})$ and the finiteness of $\text{Ш}(E/\mathbb{Q})[p^\infty]$

## Proof depends on

- [Local root numbers and global root-number product formula for elliptic curves over Q](local-root-numbers-of-an-elliptic-curve.md), for the local-to-global factorization of $w(E)$
- [Isogeny invariance of the strong Birch and Swinnerton-Dyer conjecture](../invariants-and-conjecture/isogeny-invariance-of-strong-bsd.md), for comparing BSD quotients under isogenies
- [A finite Shafarevich–Tate group of an elliptic curve has square order](../invariants-and-conjecture/square-order-of-finite-sha.md), for the alternating Cassels–Tate pairing on the non-divisible quotient of $\text{Ш}$

## Sources

- Tim Dokchitser and Vladimir Dokchitser, [*On the Birch–Swinnerton-Dyer quotients modulo squares*](https://doi.org/10.4007/annals.2010.172.567), Ann. of Math. 172 (2010), 567–596, Theorem 1.4, p. 569.
