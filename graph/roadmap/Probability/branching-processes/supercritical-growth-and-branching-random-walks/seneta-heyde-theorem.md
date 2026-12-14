# The Seneta–Heyde theorem

Let $\nu$ be a probability law on $\mathbb N$ (the offspring law) whose
[mean offspring number](../galton-watson-process/mean.md)
$m=\sum_{k\ge0}k\,\nu(\{k\})$ satisfies $1<m<\infty$. Let $(Z_n)_{n\ge0}$ be
the generation sizes of the
[labelled Galton–Watson tree](../galton-watson-process/ulam-harris-labelled-galton-watson-trees-and-pro.md)
with offspring law $\nu$ started from one root, so that $Z_0=1$ and $Z_n$ has
the [generation-size law](../galton-watson-process/law.md), and let $q$ be its
[extinction probability](../galton-watson-process/extinction-prob.md); $q<1$
by the [extinction criterion](../galton-watson-process/extinction-prob-eq-one-iff.md).
Then there are constants $c_0,c_1,c_2,\ldots\in(0,\infty)$ such that:

1. the limit $W=\lim_{n\to\infty}Z_n/c_n$ exists almost surely and lies in $[0,\infty)$;
2. $\mathbb P(W=0)=q$;
3. $c_{n+1}/c_n\to m$ as $n\to\infty$.

No moment condition beyond a finite mean is assumed. On extinction $Z_n=0$
for all large $n$, so $W=0$ there; with item 2, $W>0$ almost surely on
survival, and the events $\{W>0\}$ and $\{Z_n\ge1\text{ for every }n\}$
differ by a null set.

## Depends on

- [Mean offspring number](../galton-watson-process/mean.md)
- [Labelled Galton–Watson trees and projection to generation counts](../galton-watson-process/ulam-harris-labelled-galton-watson-trees-and-pro.md)
- [Generation-size law of a Galton–Watson process](../galton-watson-process/law.md)
- [Extinction probability of a Galton–Watson process](../galton-watson-process/extinction-prob.md)
- [Galton–Watson extinction criterion](../galton-watson-process/extinction-prob-eq-one-iff.md)

## Proof depends on

- [Generating-function martingales of a Galton–Watson process](generating-function-martingale-of-a-galton-watson-process.md)
- [Logarithmic ratio of the offspring generating function near 1](logarithmic-ratio-of-the-offspring-generating-function.md)
- [Inherited properties of Galton–Watson trees](inherited-properties-of-galton-watson-trees.md)
- [Extinction probability is the least fixed point](../galton-watson-process/is-least-extinction-prob.md)
- [Martingale almost-sure convergence theorem](../../martingales/martingale-convergence-theorems/exists-ae-tendsto-of-pos-part-bdd-2.md)

## Remarks

The source's claims beyond the statement above. The proof gives a recipe
for the constants, $c_n=-1/\log s_n$ for a sequence $s_n\uparrow1$ with
$s_0\in(q,1)$ and $f(s_{n+1})=s_n$, where $f$ is the offspring generating
function, but does not immediately give estimates for them (Section 5.1, p. 138). When
$\sum_{k\ge1}k\log k\,\nu(\{k\})=\infty$, $Z_n$ grows more slowly than its mean
$m^n$, but still at a nearly deterministic rate that falls a little short of
$m^n$ (Section 5.1, p. 137). The theorem also
follows from Grey's theorem on the limit of the share $Z_n/(Z_n+Z_n')$ of
one of two independent Galton–Watson processes with the same offspring law
(Exercises 5.29 and 5.31, p. 170, and the comments on them, pp. 612–613).

Other pages state these related results. The [Kesten–Stigum theorem](../galton-watson-process/kesten-stigum-l-log-l-criterion.md)
treats the normalisation $m^n$, and
[Seneta–Heyde constants compared with the mean](limit-of-the-seneta-heyde-constants-relative-to-the-mean.md)
records how $c_n$ compares with $m^n$.

## Sources

- R. Lyons and Y. Peres, *Probability on Trees and Networks*, corrected edition of August 19, 2026, <https://rdlyons.pages.iu.edu/prbtree/book.pdf>, Section 5.1, the Seneta–Heyde theorem, items (i)–(iii), and its proof, which takes $c_n=-1/\log s_n>0$ (pp. 137–138); comments on Exercise 5.31, for the limit being positive and finite almost surely on nonextinction (p. 613).
- E. Seneta, "On recent theorems concerning the supercritical Galton–Watson process", Annals of Mathematical Statistics 39 (1968), 2098–2102, <https://doi.org/10.1214/aoms/1177698037> (not read; unverified). Credited for the theorem in Lyons and Peres, Section 5.1, p. 137.
- C. C. Heyde, "Extension of a result of Seneta for the super-critical Galton–Watson process", Annals of Mathematical Statistics 41 (1970), 739–742, <https://doi.org/10.1214/aoms/1177697127> (not read; unverified). Credited for the theorem in Lyons and Peres, Section 5.1, p. 137.
- K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), Chapter I, Section 10, <https://doi.org/10.1007/978-3-642-65371-1> (not read; unverified).
