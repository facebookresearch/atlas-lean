# The fundamental lemma for spherical Hecke functions on GLₙ

Let $E/F$ be an unramified extension of non-archimedean local fields of characteristic zero and degree
$\ell$, with Galois generator $\sigma$. For $n\ge 1$, put $G=\mathrm{GL}_n$. For $K=F,E$ use Haar
measure on $G(K)$ giving $G(\mathcal O_K)$ volume one, where $\mathcal O_K$ is the ring of integers.
Let $\mathcal H_K$ be the convolution algebra of compactly supported complex functions bi-invariant
under this subgroup. Define $b:\mathcal H_E\to\mathcal H_F$ by the Satake transforms

$$
\widehat{b\phi}(z_1,\ldots,z_n)=\widehat\phi(z_1^\ell,\ldots,z_n^\ell),
\qquad z_i\in\mathbb C^\times.
$$

Write $\mathcal N\delta$ for the $G(F)$-class conjugate over $E$ to
$\delta\sigma(\delta)\cdots\sigma^{\ell-1}(\delta)$ for $\delta\in G(E)$. For regular semisimple
$\gamma\in G(F)$ let $O_\gamma$ be the ordinary orbital integral. When $\gamma$ represents
$\mathcal N\delta$, integrate $x\mapsto\phi(x^{-1}\delta\sigma(x))$ on the left quotient of $G(E)$
by the stabilizer of $\delta$ under twisted conjugation to obtain $TO_{\delta,\sigma}(\phi)$.
Use the same Haar measure on the two centralizers under their identification and quotient measures
in both integrals.

**Theorem.** For every $\phi\in\mathcal H_E$ and every such regular semisimple $\gamma$,

$$
O_\gamma(b\phi)=
\begin{cases}
TO_{\delta,\sigma}(\phi) & [\gamma]=\mathcal N\delta,\\
0 & [\gamma]\text{ is not a norm}.
\end{cases}
$$

## Expansion

After descent to the elliptic case, separate the regular Hecke functions of Corollary 4.8 from the
unit elements of Proposition 4.9. For the extension to arbitrary spherical functions, record the two
auxiliary split places in the simple trace formulas (4.4)–(4.5), the approximation in Lemma 4.10
and the vanishing off norms in Lemma 4.11. This use of simple trace formulas precedes the invariant
comparison of Chapter 2.

## Depends on

- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for the two Satake transforms
- [Orbital integrals, stable orbital integrals, and Shalika germ expansion](../../trace-formula-shimura-and-global-langlands/orbital-integrals-and-shalika-germs.md), for ordinary orbital integrals
- [The twisted trace formula and the fundamental lemma for cyclic base change of GLₙ](../twisted-trace-formula-and-fundamental-lemma-for-base-change.md), for the norm and twisted orbital integrals

## Proof depends on

- [The twisted trace formula and the fundamental lemma for cyclic base change of GLₙ](../twisted-trace-formula-and-fundamental-lemma-for-base-change.md), for Kottwitz's unit-element identity (Chapter 1, Proposition 4.9) away from the chosen places
- [Essentially square-integrable representations of GLₙ](../../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/essentially-square-integrable-representations-of-gl-n.md), for the Steinberg representations in the elliptic comparison
- [Harish-Chandra's finiteness theorem for automorphic forms](../../automorphic-forms-on-reductive-groups/harish-chandra-finiteness-theorem.md), for finiteness after fixing the archimedean data in (4.7)

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Introduction, pp. ix–x; Chapter 1, Lemma 1.1,
  p. 3, §3, p. 20, §4, pp. 32, 37, Theorem 4.5, pp. 39–40, and proof, pp. 40–47.
