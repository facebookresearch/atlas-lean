# The defect-guarded substitution for a Minsky run

**Definition (Wolter and Zakharyaschev, §2, Lemma 2.6, p. 8, equation (3)).** Fix a finite two-register Minsky run $c_0,\ldots,c_\ell$, with $c_i=(t_i,k_i,l_i)$ giving the state and the two register values. For $0\le i<\ell$, let $D_i$ be the defect formula for the step from $c_i$ to $c_{i+1}$. Put $m_i=k_i-1$ if this step takes the positive branch of a decrement of register 1, and put $m_i=k_i$ otherwise. Likewise put $n_i=l_i-1$ if the step takes the positive branch of a decrement of register 2, and put $n_i=l_i$ otherwise. The zero branch of a decrement never lowers the marker index.

Let $p_1,p_2$ be the propositional variables in the counter selectors, and let $\alpha^r_j$ be the variable-free marker for value $j$ of register $r\in\{1,2\}$. The substitution $\sigma$ is specified on these two variables by

$$
\sigma(p_1)=\bigvee_{i=0}^{\ell-1}(D_i\land\alpha^1_{m_i}),
\qquad
\sigma(p_2)=\bigvee_{i=0}^{\ell-1}(D_i\land\alpha^2_{n_i}).
$$

An empty disjunction denotes $\bot$. Both replacement formulas are variable-free.

## Depends on

- [The defect formula for a finite Minsky run](minsky-run-defect-formula.md)
- [The markers and selectors in Chagrov's frame](../unification-and-admissibility/chagrov-frame-markers-and-selectors.md)

## Sources

- F. Wolter and M. Zakharyaschev, “Undecidability of the unification and admissibility problems for modal and description logics,” *ACM Transactions on Computational Logic* 9(4), article 25, 2008, [doi:10.1145/1380572.1380574](https://doi.org/10.1145/1380572.1380574); [authors' accepted manuscript, March 2007](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf), §2, Lemma 2.6, p. 8, equation (3) and the two marker choices immediately below it.
