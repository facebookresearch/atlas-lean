# Jerrum–Valiant–Vazirani theorem: equivalence of approximate counting and almost-uniform sampling

For any self-reducible $\mathsf{NP}$ search problem, approximate counting is polynomial-time equivalent to almost-uniform random sampling.

**Theorem (Jerrum, Valiant, and Vazirani, 1986).** Let $R \subseteq \Sigma^* \times \Sigma^*$ be a polynomially balanced, polynomial-time decidable relation that is downward self-reducible (the solution set $R(x)$ partitions into disjoint sub-instances $R(x_1), \dots, R(x_m)$ of smaller size in polynomial time, with $m \le \mathrm{poly}(|x|)$). Then the following two statements are equivalent:

1. There exists a fully polynomial-time randomized approximation scheme (FPRAS) computing $|R(x)|$ to within relative error $1 \pm \varepsilon$ with probability at least $3/4$ in time $\mathrm{poly}(|x|, \varepsilon^{-1})$.
2. There exists a fully polynomial-time almost-uniform sampler (FPAUS) that, on input $(x, \delta)$ with $R(x) \neq \emptyset$, outputs a witness $y \in R(x)$ whose distribution has total variation distance at most $\delta$ from the uniform distribution on $R(x)$ in time $\mathrm{poly}(|x|, \log(\delta^{-1}))$.

## Depends on

- [Polynomial time on multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/p.md)
- [BPP](../../complexity-classes/time-and-space-complexity-classes/bpp.md)

## Proof depends on

- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Expansion

Formalize polynomially balanced relations, downward self-reducibility trees, FPRAS for counting functions $x \mapsto |R(x)|$, and FPAUS in total variation distance. Prove both reductions: (1) FPAUS $\Rightarrow$ FPRAS by decomposing $|R(x)|^{-1}$ as a telescoping product of branching ratios $|R(x_{i+1})|/|R(x_i)|$ along a path of polynomially many sub-instances where each ratio is $\ge 1/\mathrm{poly}(|x|)$, estimating each ratio by empirical frequencies from the sampler and applying Chebyshev/Chernoff concentration; (2) FPRAS $\Rightarrow$ FPAUS by walking down the self-reducibility tree choosing child $j$ with probability proportional to the FPRAS estimate of $|R(x_j)|$ and bounding cumulative total variation error.

## Sources

- M. R. Jerrum, L. G. Valiant, and V. V. Vazirani, "Random generation of combinatorial structures from a uniform distribution", *Theoretical Computer Science* 43 (1986), 169–188.
