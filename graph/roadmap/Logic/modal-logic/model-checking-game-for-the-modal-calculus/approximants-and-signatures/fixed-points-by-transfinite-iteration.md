# Fixed points of a monotone map on a powerset are reached by transfinite iteration

Let $S$ be a set and let $f$ be a map from subsets of $S$ to subsets of $S$ that is monotone for inclusion: $f(A) \subseteq f(B)$ whenever $A \subseteq B \subseteq S$. Define the iterates of $f$ from $\emptyset$ by transfinite recursion: $f^{0}(\emptyset) = \emptyset$, $f^{\alpha+1}(\emptyset) = f(f^{\alpha}(\emptyset))$, and $f^{\lambda}(\emptyset) = \bigcup_{\beta < \lambda} f^{\beta}(\emptyset)$ for a limit ordinal $\lambda$. Define the iterates of $f$ from $S$ dually: $f^{0}(S) = S$, $f^{\alpha+1}(S) = f(f^{\alpha}(S))$, and $f^{\lambda}(S) = \bigcap_{\beta < \lambda} f^{\beta}(S)$ for a limit ordinal $\lambda$. Let $\kappa$ be the least cardinal greater than the cardinality $|S|$ of $S$. Then the [least fixed point](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md) and the [greatest fixed point](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md) of $f$, in the complete lattice of subsets of $S$ ordered by inclusion, are

$$\operatorname{lfp} f = \bigcup_{\alpha < \kappa} f^{\alpha}(\emptyset), \qquad \operatorname{gfp} f = \bigcap_{\alpha < \kappa} f^{\alpha}(S),$$

where $\alpha$ ranges over the ordinals less than $\kappa$.

## Remarks

The source presents this as standard theory: iterating a monotone function on a lattice from its least element produces an increasing sequence whose join is the least fixed point; the number of steps may be transfinite, but is at most the successor cardinal of the size of the lattice or, on the powerset of $S$, of the size of $S$; dually, iterating from $S$ produces a decreasing sequence whose meet is the greatest fixed point (Bradfield and Stirling, §3.2, pp. 6–7, paraphrased).

The source's claims beyond the statement above. Using infinitary disjunctions and conjunctions, the source writes $\mu Z.\varphi(Z)$ as the disjunction of the formulas $\varphi^{\alpha}(\bot)$ for $\alpha < \kappa$ and $\nu Z.\varphi(Z)$ as the conjunction of the $\varphi^{\alpha}(\top)$, and it notes that $\kappa = \aleph_1$ suffices when the set of states is countable (§3.2, p. 7, paraphrased). For a finite set of states, its bound is the one on [the page on finite Kripke models](finite-model-fixpoints-by-iteration.md).

The page adds the convention that, at a limit ordinal, the iterate from $\emptyset$ is the union of the earlier iterates from $\emptyset$, and the iterate from $S$ the intersection of the earlier iterates from $S$; the source speaks only of the rising chain of iterates with the least fixed point as its limit, and of the dual falling chain (§3.2, pp. 6–7).

## Depends on

- [Least fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)
- [Greatest fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md)

## Proof depends on

- [The least fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)
- [The greatest fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md)

## Sources

- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, Chapter 12, pp. 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the [authors' preprint](https://www.julianbradfield.org/Research/MLH-bradstir.pdf) of 15 November 2005, whose page numbers are used here: §3.2, pp. 6–7.
