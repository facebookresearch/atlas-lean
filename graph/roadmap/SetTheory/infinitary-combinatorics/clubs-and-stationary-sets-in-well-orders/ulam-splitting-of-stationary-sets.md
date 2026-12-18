# Ulam's splitting of stationary subsets of a successor cardinal

Let $\lambda$ be an infinite cardinal and let $S$ be a [stationary](is-stationary.md) subset of the successor cardinal $\lambda^+$, in the well-order of the ordinals below $\lambda^+$. Then there are stationary subsets $S_\xi$ of $\lambda^+$, for $\xi < \lambda^+$, that are pairwise disjoint and whose union is $S$.

The proof uses an Ulam matrix. Fix injections $f_\rho : \rho \to \lambda$ for $\rho < \lambda^+$ and put $A^\xi_\alpha = \{\rho \in S : \rho > \alpha,\ f_\rho(\alpha) = \xi\}$ for $\xi < \lambda$ and $\alpha < \lambda^+$. For fixed $\xi$ the sets $A^\xi_\alpha$ are pairwise disjoint, and for fixed $\alpha$ the sets $A^\xi_\alpha$ cover $S \setminus (\alpha + 1)$. Since the union of at most $\lambda$ nonstationary subsets of $\lambda^+$ is nonstationary, for each $\alpha$ some $A^{h(\alpha)}_\alpha$ is stationary, and a single $\xi$ equals $h(\alpha)$ for $\lambda^+$ many $\alpha$.

## Informally uses

- [Intersections of fewer than cofinality many clubs](intersection-of-few-clubs.md): Monk's proof uses that the union of at most $\lambda$ nonstationary subsets of $\lambda^+$ is nonstationary.

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 23, the definition of the Ulam matrix, Theorem 23.11 (Ulam) and Theorem 23.12(i) with its proof (apply Theorem 23.11 to the nonstationary ideal, then add the remainder of $S$ to the first piece).
- P. Koepke, *Set Theory*, lecture notes, University of Bonn, winter semester 2018/19, <https://www.math.uni-bonn.de/ag/logik/teaching/2018WS/set_theory/current_scriptum.pdf>: Section 16, Theorem 148, with a proof through Fodor's lemma.
