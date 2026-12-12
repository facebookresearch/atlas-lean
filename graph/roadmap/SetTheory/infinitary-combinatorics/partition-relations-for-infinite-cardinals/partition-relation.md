# Partition relation for cardinals

Let $\kappa$, $\sigma$ and $\rho$ be cardinals and let $\langle \lambda_\alpha : \alpha < \rho \rangle$ be a sequence of cardinals. For a set $X$ write $[X]^\sigma$ for the set of subsets of $X$ of cardinality $\sigma$. The *partition relation* $\kappa \to (\langle \lambda_\alpha : \alpha < \rho \rangle)^\sigma$ holds if $\rho \ne 0$, $1 \le \sigma \le \lambda_\alpha \le \kappa$ for all $\alpha < \rho$, and for every function $f : [\kappa]^\sigma \to \rho$ there are a colour $\alpha < \rho$ and a set $\Gamma \subseteq \kappa$ of cardinality $\lambda_\alpha$ with $f(s) = \alpha$ for every $s \in [\Gamma]^\sigma$. The exponent $\sigma$ need not be finite.

## Remarks

Monk (Chapter 20, before Theorem 20.12) defines the relation only for a nonzero $\rho$ and cardinals with $1 \le \sigma \le \lambda_\alpha \le \kappa$. On those parameters the relation here is his, and its negation, written $\kappa \not\to (\langle \lambda_\alpha : \alpha < \rho \rangle)^\sigma$, is the negation of his. For any other parameters the relation here is false. A set $\Gamma$ as above is *homogeneous* for $f$.

For two colours one writes $\kappa \to (\lambda_0, \lambda_1)^\sigma$, and when all $\lambda_\alpha$ equal one cardinal $\lambda$ one writes $\kappa \to (\lambda)^\sigma_\rho$ (Monk, Chapter 24, before Theorem 24.7). The relation $\kappa \to (\mu)^2_2$, equivalently $\kappa \to (\mu, \mu)^2$, is the [partition relation for pairs with two colours](../partition-calculus/arrows-pairs.md). The relation depends only on the cardinal $\kappa$: any set of cardinality $\kappa$ may replace $\kappa$ itself.

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 20, the definition of $\kappa \to (\langle \lambda_\alpha : \alpha < \rho \rangle)^\sigma$ before Theorem 20.12, and Chapter 24, the notation $\kappa \to (\lambda)^\nu_\mu$ before Theorem 24.7.
- P. Koepke, *Set Theory*, lecture notes, University of Bonn, winter semester 2018/19, <https://www.math.uni-bonn.de/ag/logik/teaching/2018WS/set_theory/current_scriptum.pdf>: Section 23, Definitions 183 and 187 (the ordinal form, with homogeneous sets of a given order type).
