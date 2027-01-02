# The logarithmic offspring moment controls size-biased tree growth

Let a Galton–Watson tree start from one root with offspring law
$\mathbb P(L=k)=p_k$ for $k=0,1,\ldots$ and mean $1<m=\mathbb E L<\infty$.
Let $Q_*$ be the
[size-biased marked-tree law](size-biased-galton-watson-measure-and-spine-deco.md)
and $Q$ its projection to unmarked trees. At a spine vertex the offspring
count $\widehat L$ has law $Q_*(\widehat L=k)=kp_k/m$ for $k\ge1$.
Write $Y=\widehat L-1$ for the number of children off the spine.

Let $Z_n$ count the vertices in generation $n\ge0$. Set $W_n=Z_n/m^n$ and
$\overline W=\limsup_{n\to\infty} W_n\in[0,\infty]$. Use the convention
$\log^+ x=\log(\max\{1,x\})$ for $x\ge0$, with $0\log^+0=0$. Then:

- If $\mathbb E[L\log^+L]<\infty$, then $W_n$ converges to a finite limit
  $Q$-almost surely.
- If $\mathbb E[L\log^+L]=\infty$, then $\overline W=\infty$
  $Q$-almost surely.

The size-bias identity holds in $[0,\infty]$:

$$\mathbb E_{Q_*}[\log\widehat L]=m^{-1}\mathbb E[L\log^+L].$$

These expectations are finite if and only if $\mathbb E_{Q_*}[\log^+Y]<\infty$.

## Depends on

- [Mean offspring number](mean.md)
- [Labelled Galton–Watson trees and generation counts](ulam-harris-labelled-galton-watson-trees-and-pro.md)
- [Size-biased tree and off-spine immigration](size-biased-galton-watson-measure-and-spine-deco.md)

## Proof depends on

- [Tail-sum formula for a nonnegative integer-valued random time](../../hypothesis-testing/sequential-tests-and-quickest-change-detection/lintegral-enat-eq-tsum.md)
- [First Borel–Cantelli lemma](../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Second Borel–Cantelli lemma](../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/second-borel-cantelli-lemma/measure-limsup-eq-one.md)
- [Conditional expectation of an independent function](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-of-an-independent-variable.md)
- [Martingale almost-sure convergence theorem](../../martingales/martingale-convergence-theorems/exists-ae-tendsto-of-pos-part-bdd-2.md)
- [Product measure by vertical sections](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md)

## Sources

- R. Lyons and Y. Peres, *Probability on Trees and Networks*, corrected edition of August 19, 2026, <https://rdlyons.pages.iu.edu/prbtree/book.pdf>, Lemma 12.1, Exercise 12.2, the size-bias identity and Theorem 12.3 (Seneta's immigration theorem). The compensated conditional martingale $R_n$ writes out the finite-growth argument using only a martingale, avoiding an unstated submartingale prerequisite.
