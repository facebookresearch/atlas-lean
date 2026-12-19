# A run defect fixes the substituted counter markers

**Lemma (Wolter and Zakharyaschev, §2, Lemma 2.6, p. 9, equation (4)).** Fix a finite two-register Minsky run of length $\ell$ with defect formulas $D_i$ and defect-guarded substitution $\sigma$ for the register variables $p_1,p_2$. For $0\le i<\ell$, let $\alpha^1_{m_i}$ and $\alpha^2_{n_i}$ be the two counter markers assigned to the $i$th disjunct in the substitution, with the index lowered only for a positive decrement of that register. Suppose $D_i$ holds at a world of a Kripke model $M$. Then, at every world $x$ of $M$,

$$
M,x\models\sigma(p_1)\ \Longleftrightarrow\ M,x\models\alpha^1_{m_i},
\qquad
M,x\models\sigma(p_2)\ \Longleftrightarrow\ M,x\models\alpha^2_{n_i}.
$$

## Proof

The active defect $D_i$ holds at every world, and every other defect is false at every world. In each of the two disjunctions defining the substitution, only the $i$th disjunct can hold. Its guard is true, so the disjunct has exactly the truth of its counter marker. No transitivity of the accessibility relation is required.

## Depends on

- [The defect-guarded substitution for a Minsky run](minsky-run-ground-substitution.md)

## Proof depends on

- [A run defect selects the first missing configuration](minsky-run-first-missing-configuration.md)

## Sources

- F. Wolter and M. Zakharyaschev, “Undecidability of the unification and admissibility problems for modal and description logics,” *ACM Transactions on Computational Logic* 9(4), article 25, 2008, [doi:10.1145/1380572.1380574](https://doi.org/10.1145/1380572.1380574); [authors' accepted manuscript, March 2007](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf), §2, Lemma 2.6, pp. 8–9, equations (2)–(4).
