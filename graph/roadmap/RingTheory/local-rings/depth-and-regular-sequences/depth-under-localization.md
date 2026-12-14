# Depth under localization

Let $R$ be a local Noetherian ring, $M$ a finite $R$-module, and $\mathfrak p \subset R$ a
[prime ideal](../../commutative-rings/prime-ideals-and-radicals/prime-ideal.md).
Write $R_{\mathfrak p}$ and $M_{\mathfrak p}$ for the
[localizations](../../../Algebra/modules/module-localization.md) at
$S = R \setminus \mathfrak p$. Then

$$
\operatorname{depth}(M_{\mathfrak p}) + \dim(R/\mathfrak p)
\geq \operatorname{depth}(M).
$$

Here depth is taken over $R_{\mathfrak p}$ for $M_{\mathfrak p}$ and over $R$ for $M$,
and $\dim(R/\mathfrak p)$ is the Krull dimension of the quotient ring.
If $M_{\mathfrak p} = 0$, then $\operatorname{depth}(M_{\mathfrak p}) = \infty$.

## Expansion

Establish the cited steps of the proof of Stacks Lemma 10.72.10: the depth bound
at associated primes (lemma-depth-dim-associated-primes), prime avoidance
(lemma-silly), finiteness of associated primes (lemma-finite-ass), and the
characterization of zero divisors through associated primes
(lemma-ass-zero-divisors). Match the hypotheses and conclusions of
lemma-depth-drops-by-one to the linked depth-drop pages, including its use
after localization. The induction on depth also requires a stated justification.
These proof dependencies remain open.

## Depends on

- [Prime ideal](../../commutative-rings/prime-ideals-and-radicals/prime-ideal.md)
- [Localization of a module](../../../Algebra/modules/module-localization.md)
- [Depth of a module over a local ring](local-depth.md)

## Proof depends on

- The depth bound at associated primes: Stacks, proof of Lemma 10.72.10, lemma-depth-dim-associated-primes.
- Prime avoidance: Stacks, proof of Lemma 10.72.10, lemma-silly.
- Finiteness of associated primes: Stacks, proof of Lemma 10.72.10, lemma-finite-ass.
- The characterization of zero divisors through associated primes: Stacks, proof of Lemma 10.72.10, lemma-ass-zero-divisors.
- [Depth drops by one modulo a nonzerodivisor](depth-quot-smul-top-add-one.md)
- [Depth drops by one modulo a nonzerodivisor](depth-quot-smul-top.md)
- Depth dropping by one modulo a nonzerodivisor, including after localization: Stacks, proof of Lemma 10.72.10, lemma-depth-drops-by-one.
- Induction on depth: Stacks, proof of Lemma 10.72.10.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.72 (Depth), Lemma 10.72.10, TeX source label lemma-depth-localization, revision a04446e57ec1fbc252a871afcec7752fb2807b14.
