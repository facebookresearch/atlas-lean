# Helfgott's polylogarithmic diameter bound for $\mathrm{SL}_2(\mathbb{F}_p)$

There exists an absolute constant $C > 0$ such that for every prime $p$, the worst-case Cayley diameter of $\mathrm{SL}_2(\mathbb{F}_p)$ satisfies $\mathrm{diam}(\mathrm{SL}_2(\mathbb{F}_p)) \le (\log |\mathrm{SL}_2(\mathbb{F}_p)|)^C$, verifying Babai's conjecture for $\mathrm{PSL}_2(\mathbb{F}_p)$.

There exists an absolute constant $C > 0$ such that for every prime $p$ (and hence for every simple quotient $\mathrm{PSL}_2(\mathbb{F}_p)$ with $p \ge 5$), the worst-case Cayley diameter obeys

$$\mathrm{diam}\bigl(\mathrm{SL}_2(\mathbb{F}_p)\bigr) \le \bigl(\log |\mathrm{SL}_2(\mathbb{F}_p)|\bigr)^C,$$

where $\log$ is the natural logarithm (note $|\mathrm{SL}_2(\mathbb{F}_p)| = p(p^2 - 1) \ge 6$ for every prime $p \ge 2$, so $\log |\mathrm{SL}_2(\mathbb{F}_p)| > 1.79$ and the bound holds for all primes including $p = 2$, where $\mathrm{SL}_2(\mathbb{F}_2) \cong S_3$ has diameter $3$). Iterating Helfgott's product theorem in $\mathrm{SL}_2(\mathbb{F}_p)$ grows any symmetric generating set past $|\mathrm{SL}_2(\mathbb{F}_p)|^{1 - \delta}$ (for any sufficiently small $\delta \in (0, 1/9)$) in polylogarithmically many steps, after which Frobenius's representation degree bound $D(\mathrm{SL}_2(\mathbb{F}_p)) \ge (p - 1)/2$ and the Nikolov–Pyber triple-product covering theorem cover the entire group in three additional steps.

## Depends on

- [Worst-case Cayley diameter of a finite group](../../finite-simple-groups/babai-diameter-conjecture/worst-case-diameter-of-a-finite-group.md)

## Proof depends on

- [Worst-case Cayley diameter of a finite group](../../finite-simple-groups/babai-diameter-conjecture/worst-case-diameter-of-a-finite-group.md)
- [Polylogarithmic diameter bound from uniform tripling growth](../../finite-simple-groups/babai-diameter-conjecture/diameter-bound-from-tripling-growth.md)
- [Nikolov–Pyber triple-product covering theorem for quasirandom groups](nikolov-pyber-triple-product-covering.md)
- [Helfgott's product theorem in $\mathrm{SL}_2(\mathbb{F}_p)$](../../../GraphTheory/algebraic-graph-theory/bourgain-gamburd-spectral-expansion/helfgott-sl2-product-theorem.md)
- [Frobenius representation lower bound and quasirandomness of $\mathrm{SL}_2(\mathbb{F}_p)$](../../../GraphTheory/algebraic-graph-theory/bourgain-gamburd-spectral-expansion/frobenius-quasirandomness-sl2.md)

## Sources

- H. A. Helfgott, *Growth and generation in $\mathrm{SL}_2(\mathbb{Z}/p\mathbb{Z})$*, Ann. of Math. 167(2) (2008), 601–623, Corollary 1, [DOI: 10.4007/annals.2008.167.601](https://doi.org/10.4007/annals.2008.167.601).
