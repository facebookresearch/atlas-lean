# Steiner's porism

Let $\alpha$ and $\beta$ be circles in the Euclidean plane with $\beta$ inside $\alpha$: the radius of $\beta$ is positive and $|O_\alpha O_\beta| + r_\beta < r_\alpha$. Call a circle $\gamma$ *admissible* if it is internally tangent to $\alpha$ and externally tangent to $\beta$, that is, $|O_\gamma O_\alpha| = r_\alpha - r_\gamma$ and $|O_\gamma O_\beta| = r_\beta + r_\gamma$ with $r_\gamma > 0$. For $n \ge 3$, a *closed Steiner chain* of length $n$ is a sequence $\gamma_1, \dots, \gamma_n$ of admissible circles whose open discs are pairwise disjoint and such that $\gamma_i$ and $\gamma_{i+1}$ are externally tangent for $i = 1, \dots, n$, indices taken modulo $n$.

If a closed Steiner chain of length $n$ exists, then for every admissible circle $\gamma$ there is a closed Steiner chain $\gamma_1, \dots, \gamma_n$ of length $n$ with $\gamma_1 = \gamma$.

Proof: an inversion maps $\alpha$ and $\beta$ onto concentric circles, the admissible circles onto the equal circles in the annulus between them, and closed chains onto closed chains, and a rotation about the common center moves any admissible circle of the concentric picture to any other.

## Depends on

None among the pages; admissible circles and Steiner chains are defined in the statement.

## Proof depends on

- [Inverting two disjoint circles into concentric circles](inversion-to-concentric-circles.md): the inversion that makes $\alpha$ and $\beta$ concentric, with center inside $\beta$.
- [Image of a circle under inversion](inversion-image-of-circle.md): admissible circles and tangencies go to circles and tangencies, as inversion is a bijection of the punctured plane mapping circles that avoid the center onto circles.

## Sources

- K. S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>, Theorem 10.2.2 (Steiner's porism).
- R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, 1929, §§158–160, pp. 113–114 (a Steiner chain inverts into a chain between two concentric circles; if two circles admit a Steiner chain they admit infinitely many, and any circle of the same tangent system is a member of one).
- *Steiner chain*, Wikipedia, https://en.wikipedia.org/wiki/Steiner_chain, introduction and section "Annular case and feasibility criterion".
