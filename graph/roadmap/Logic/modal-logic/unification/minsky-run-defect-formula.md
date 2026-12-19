# The defect formula for a finite Minsky run

**Definition (Wolter and Zakharyaschev, §2, Lemma 2.6, p. 8, equation (2)).** Fix a finite run $c_0,\ldots,c_\ell$ of a deterministic two-register Minsky program, with $c_j=(t_j,k_j,l_j)$ denoting the state and the two register values at index $j$. Write $C_j=E\varepsilon(t_j,\alpha^1_{k_j},\alpha^2_{l_j})$ for the configuration formula, where $\varepsilon$ is the modal configuration test, $\alpha^1_{k_j}$ and $\alpha^2_{l_j}$ are the counter markers, and $E$ means that its argument holds at some world of the frame. For each $0\le i<\ell$, the defect formula at index $i$ is

$$
D_i=\left(\bigwedge_{j=0}^{i} C_j\right)\land\neg C_{i+1}.
$$

It requires a witness for every configuration through index $i$ and no witness for the configuration at index $i+1$. There is no additional conjunct for $j>i+1$; repeated configurations still have identical truth values.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [The modal formula encoding a Minsky reachability query](../unification-and-admissibility/minsky-reachability-modal-formula.md)
- [Truth of universal possibility](../unification-and-admissibility/satisfies-some.md)

## Sources

- F. Wolter and M. Zakharyaschev, “Undecidability of the unification and admissibility problems for modal and description logics,” *ACM Transactions on Computational Logic* 9(4), article 25, 2008, [doi:10.1145/1380572.1380574](https://doi.org/10.1145/1380572.1380574); [authors' accepted manuscript, March 2007](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf), §2, Lemma 2.6, p. 8, equation (2).
