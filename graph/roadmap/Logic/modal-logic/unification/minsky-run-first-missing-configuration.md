# A run defect selects the first missing configuration

**Lemma (Wolter and Zakharyaschev, §2, Lemma 2.6, pp. 8–9, after equation (2) and at the start of Case 2).** For a finite Minsky run of length $\ell$, let $C_j$ assert the existence of a world representing the configuration at index $j$, and let $D_i$ be its defect formula for $0\le i<\ell$. In any Kripke model, $D_i$ holds at a world exactly when the first false $C_j$ is $C_{i+1}$. If $D_i$ holds at one world, it holds at every world and no other $D_h$ holds anywhere. In particular, if $C_0$ holds and $C_\ell$ fails at a world, exactly one defect holds there.

## Proof

Each $C_j$ starts with universal possibility $E$, so its truth is independent of the world of evaluation. The conjunction defining $D_i$ requires all of $C_0,\ldots,C_i$ to hold and $C_{i+1}$ to fail. If $i<h$, then $D_h$ requires $C_{i+1}$ to hold, so the two defects cannot occur even at different worlds. If $C_0$ holds and $C_\ell$ fails, the least failing index is at least $1$ and at most $\ell$, and the preceding index gives the unique defect.

## Depends on

- [The defect formula for a finite Minsky run](minsky-run-defect-formula.md)
- [Truth of universal possibility](../unification-and-admissibility/satisfies-some.md)

## Sources

- F. Wolter and M. Zakharyaschev, “Undecidability of the unification and admissibility problems for modal and description logics,” *ACM Transactions on Computational Logic* 9(4), article 25, 2008, [doi:10.1145/1380572.1380574](https://doi.org/10.1145/1380572.1380574); [authors' accepted manuscript, March 2007](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf), §2, Lemma 2.6, p. 8, exclusivity immediately after equation (2), and p. 9, Case 2 before equation (4).
