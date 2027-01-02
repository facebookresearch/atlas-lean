# Bourgain–Gamburd uniform spectral expansion in $\mathrm{SL}_2(\mathbb{F}_p)$

If $S \subset \mathrm{SL}_2(\mathbb{Z})$ is a finite symmetric identity-free set generating a Zariski-dense subgroup, then the Cayley graphs $\mathrm{Cay}(\mathrm{SL}_2(\mathbb{F}_p), S \bmod p)$ form a uniform family of spectral expanders for all large primes $p$.

Let $S \subset \mathrm{SL}_2(\mathbb{Z}) \setminus \{I\}$ be a finite symmetric set ($S = S^{-1}$) generating a Zariski-dense subgroup $\Gamma = \langle S \rangle \le \mathrm{SL}_2(\mathbb{Z})$. For every sufficiently large prime $p$ (so that the elements of $S$ remain pairwise distinct and non-identity modulo $p$), let $\mu_p$ be the uniform probability measure on $S \bmod p$ and let $\mathrm{Cay}(\mathrm{SL}_2(\mathbb{F}_p), S \bmod p)$ be the associated simple $|S|$-regular Cayley graph.

Then there exist a prime threshold $p_0 = p_0(S)$ and a uniform spectral gap $\eta = \eta(S) > 0$ such that for every prime $p \ge p_0$, every eigenvalue $\lambda$ of the normalized random-walk operator $f \mapsto \mu_p * f$ on the orthogonal complement of constant functions satisfies

$$|\lambda| \le 1 - \eta.$$

Consequently, the simple $|S|$-regular Cayley graphs $\mathrm{Cay}(\mathrm{SL}_2(\mathbb{F}_p), S \bmod p)$ ($p \ge p_0$) form a uniform family of $(1 - \eta)$-spectral expanders.

## Depends on

- [Spectral expander](../../graph-families-and-operations/expansion-and-mixing/expander-graphs/is-spectral-expander.md)

## Proof depends on


- [Non-concentration of random walks on proper subgroups of $\mathrm{SL}_2(\mathbb{F}_p)$](non-concentration-proper-subgroups-sl2.md)
- [Bourgain–Gamburd $\ell^2$-flattening lemma in $\mathrm{SL}_2(\mathbb{F}_p)$](bourgain-gamburd-l2-flattening-lemma.md)
- [Frobenius representation lower bound and quasirandomness of $\mathrm{SL}_2(\mathbb{F}_p)$](frobenius-quasirandomness-sl2.md)
- [Spectral expander](../../graph-families-and-operations/expansion-and-mixing/expander-graphs/is-spectral-expander.md)
- [Spectral gap from a logarithmic-time walk bound in $\mathrm{SL}_2(\mathbb{F}_p)$](sl2-log-time-l2-spectral-gap.md)

## Expansion

(1) Verify that reduction modulo $p$ is injective on $S\cup\{I\}$ for all sufficiently large primes. For an explicit threshold, bound the absolute entrywise differences between matrices in $S\cup\{I\}$, rather than just the absolute entries of $S$. This preserves $|S|$ distinct elements in the reduction and rules out loops.

(2) Starting from non-concentration at $k_0=\lfloor c_1\log p\rfloor$, verify the flattening hypotheses at the successive dyadic times where the norm is still above the target. Show that for some $K=2^j k_0$ with $j$ bounded independently of $p$ (so $K=O(\log p)$), one has $\|\mu_p^{*K}\|_2\le |\mathrm{SL}_2(\mathbb{F}_p)|^{-1/2}p^{1/4}$, with the norm taken using counting measure.

(3) Once that norm estimate holds, the [logarithmic-time spectral gap criterion](sl2-log-time-l2-spectral-gap.md) applies with $\varepsilon=1/4$. Its Frobenius trace argument bounds every eigenvalue on the orthogonal complement of constants in absolute value, and thus also bounds the second eigenvalue from above.

## Remarks

Uniform spectral expansion implies rapid pseudorandom edge distribution via the [Expander mixing lemma](../../graph-families-and-operations/expansion-and-mixing/expander-graphs/expander-mixing-lemma.md).

## Sources

- J. Bourgain and A. Gamburd, *Uniform expansion bounds for Cayley graphs of $\mathrm{SL}_2(\mathbb{F}_p)$*, Ann. of Math. 167(2) (2008), 625–642, Theorem 1, [DOI: 10.4007/annals.2008.167.625](https://doi.org/10.4007/annals.2008.167.625).
