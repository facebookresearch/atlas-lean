# A regular local ring is a unique factorization domain

Every [regular local ring](regular-local-ring.md) is a unique factorization domain.

The cases of dimension at most two are
[Regular local rings of dimension at most two are UFDs](unique-factorization-monoid-of-ring-krul.md).

## Proof sketch

Induct on $\dim R$. Choose $x \in \mathfrak m \setminus \mathfrak m^2$; then $R/xR$ is regular,
hence a domain, so $x$ is prime. A Noetherian domain is a UFD once every height one prime
$\mathfrak p$ is principal, and one may assume $x \notin \mathfrak p$. Localizations of $R$ at
nonmaximal primes are regular of smaller dimension, so $\mathfrak p$ is locally principal there
and $\mathfrak p R_x$ is an invertible $R_x$-module. Since $\operatorname{Pic}(R_x) = 0$,
$\mathfrak p R_x$ is principal, and factoring a generator in $R$ shows that $\mathfrak p$ is
principal.

## Expansion

A good expansion of this node links, under Depends on, each notion its statement is built from that has no page of its own: unique factorization domains. It also links, under Proof depends on, the results its proof uses that have no page of their own: $\operatorname{Pic}(R_f) = 0$ for a regular local ring $R$ and $f \in R$ (Stacks Lemma 15.123.1); that a finitely presented module that is locally free of rank one is invertible (Stacks Lemma 10.78.2).

## Depends on

- [Regular local ring](regular-local-ring.md)

## Proof depends on

- [Regular local rings are domains](regular-local-rings-are-domains/is-domain.md)
- [Quotient of a regular local ring by a regular parameter is regular](quotient-span-singleton-of-not-mem-sq-of.md)
- [A Noetherian integral domain is a unique factorization domain if and only if every height-one prime ideal is principal](../../factorization-domains/noetherian-domain-ufd-iff-height-one-primes-principal.md)
- [Localizations of a regular local ring are regular](localization-regular.md)
- [Serre's homological characterization of regular local rings](../../syzygies-and-resolutions/projective-and-global-dimension/serre-regularity-criterion.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 15.123 (A regular local ring is a UFD), Lemmas 15.123.1 and
  15.123.2, <https://stacks.math.columbia.edu/tag/0FJH>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.120 (Factorization), Lemma 10.120.6, <https://stacks.math.columbia.edu/tag/034O>.
