# Permanent-of-Gaussians Conjecture (BosonSampling Hardness)

Is it #P-hard to approximate the permanent of an $n \times n$ matrix of independent standard complex Gaussian entries to within multiplicative error $\varepsilon$, with probability at least $1 - \delta$ over the matrix, in time polynomial in $n$, $1/\varepsilon$ and $1/\delta$? Aaronson and Arkhipov conjecture that it is.

Write $\mathcal{N}(0,1)_{\mathbb{C}}$ for the standard complex Gaussian distribution, whose real and imaginary parts are independent real Gaussians of mean $0$ and variance $1/2$, and for an $n \times n$ complex matrix $X$ let

$$\operatorname{Per}(X) = \sum_{\sigma \in S_n} \prod_{i=1}^{n} X_{i,\sigma(i)}.$$

The problem $\mathrm{GPE}_{\times}$ (Gaussian permanent estimation with multiplicative error) takes as input a matrix $X$ drawn from $\mathcal{N}(0,1)_{\mathbb{C}}^{n \times n}$, with entries specified to polynomially many bits as in the source, together with $0^{1/\varepsilon}$ and $0^{1/\delta}$, and asks for a number $z \in \mathbb{C}$; an algorithm solves it when, for all $n$, $\varepsilon$ and $\delta$,

$$\Pr_{X}\bigl[\,\lvert z - \operatorname{Per}(X) \rvert \le \varepsilon \lvert \operatorname{Per}(X) \rvert\,\bigr] \ge 1 - \delta,$$

running in time polynomial in $n$, $1/\varepsilon$ and $1/\delta$.

**Conjecture (Permanent-of-Gaussians).** $\mathrm{GPE}_{\times}$ is #P-hard: for every oracle $\mathcal{O}$ that solves $\mathrm{GPE}_{\times}$, the inclusion $\mathrm{P}^{\#\mathrm{P}} \subseteq \mathrm{BPP}^{\mathcal{O}}$ holds.

The approximation is multiplicative and required only for a $1 - \delta$ fraction of Gaussian matrices, not in the worst case; worst-case exact computation of the permanent is already #P-hard by Valiant's theorem.

## Depends on

- [The counting class $\#P$](../../complexity-classes/time-and-space-complexity-classes/sharp-p.md)
- [BPP](../../complexity-classes/time-and-space-complexity-classes/bpp.md)
- [Polynomial time with a #P oracle](../../complexity-classes/time-and-space-complexity-classes/pwith-sharp-p.md)

## Proof depends on

- [The permanent is #P-complete (Valiant)](../complexity-of-the-permanent/permanent-sharp-p-complete.md)

## What would settle it

A proof is a $\mathrm{BPP}$ reduction from a #P-complete problem to $\mathrm{GPE}_{\times}$, for instance a worst-case-to-average-case reduction for the permanent that tolerates multiplicative error on a $1 - \delta$ fraction of Gaussian inputs. A refutation must exhibit an oracle that solves $\mathrm{GPE}_{\times}$ without placing $\mathrm{P}^{\#\mathrm{P}}$ inside $\mathrm{BPP}$ relative to it; an efficient classical algorithm for $\mathrm{GPE}_{\times}$, or one in a low level of the polynomial hierarchy, would be strong evidence against the conjecture. Hardness of exact computation on most Gaussian matrices, or of approximation to exponentially small additive error, does not settle it.

## Status

As of 2026-12-12, the source poses the conjecture as open in the version cited; this page does not certify its present status. Aaronson and Arkhipov prove that exactly computing $\operatorname{Per}(X)$ for Gaussian $X$ with high probability is #P-hard, and show that the conjecture, together with their permanent anti-concentration conjecture, implies that efficient classical approximate BosonSampling would collapse the polynomial hierarchy.

## Sources

- S. Aaronson and A. Arkhipov, "The computational complexity of linear optics", *Theory of Computing* 9, 2013, doi:10.4086/toc.2013.v009a004, arXiv:1011.3245.
- L. G. Valiant, "The complexity of computing the permanent", *Theoretical Computer Science* 8, 1979, doi:10.1016/0304-3975(79)90044-6.
