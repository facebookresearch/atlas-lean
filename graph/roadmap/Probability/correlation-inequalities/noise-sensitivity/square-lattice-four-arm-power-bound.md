# Four-arm upper bound for critical square-lattice bond percolation

In independent bond percolation at parameter $1/2$ on $\mathbb Z^2$, let $\alpha_4(1,R)$ be the probability of four disjoint alternating arms from a unit neighborhood of a fixed bond to distance $R$: two open primal paths and two dual paths crossing closed primal bonds. For the square annuli of the critical planar model there are constants $C,\eta>0$ such that

$$
\alpha_4(1,R)\le C R^{-1-\eta}\qquad(R\ge 1).
$$

This is an upper bound with a power strictly greater than one, not a claim that the four-arm exponent exists or that it equals the triangular-lattice value.

## Depends on

- [Critical bond percolation measure on the square lattice](../../percolation/crossings/russo-seymour-welsh-theory/russo-seymour-welsh-bounds-for-critical-bond-per/critical-bond-measure.md).

## Proof

The argument in Chapter VIII §5 uses separation of arms to compare a bulk influence for a left-to-right crossing at scale $R$ from below with $\alpha_4(1,R)$. There are order $R^2$ bulk coordinates. The first-level Fourier mass bound from Theorems VIII.2 and VIII.4 and the relation $I_x=2\,\bigl|\widehat f(\{x\})\bigr|$ for monotone $\{0,1\}$-valued $f$ in the uniform sign basis then give $R^2\alpha_4(1,R)^2\le C'R^{-a}$ for some $a>0$. Taking a square root proves the bound.

## Expansion

Separate the arm-separation lower comparison for bulk pivotal probabilities used in (VIII.7) from the first-level Fourier mass estimate supplied by Theorems VIII.2 and VIII.4. State the comparison for the same crossing event and scale before combining the two estimates. The other source route uses Kesten's near-critical estimates; a five-arm lower bound alone does not prove the four-arm upper bound.

## Sources

- C. Garban and J. E. Steif, [*Noise Sensitivity of Boolean Functions and Percolation*](https://doi.org/10.1017/CBO9781139924160), Cambridge University Press (2015), [authors' text](https://www.math.chalmers.se/~steif/book.pdf), Proposition VI.6 and Chapter VIII §5, (VIII.7), Theorems VIII.2 and VIII.4, and Proposition IV.5. The comments following Proposition VI.6 distinguish the Kesten and exploration-based routes.
