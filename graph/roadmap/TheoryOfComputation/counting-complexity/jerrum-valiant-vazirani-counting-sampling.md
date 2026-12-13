# Jerrum–Valiant–Vazirani theorem: equivalence of approximate counting and almost-uniform sampling

For any self-reducible $\mathsf{NP}$ search relation, approximate counting is polynomial-time equivalent to almost-uniform random sampling.

**Theorem (Jerrum, Valiant, and Vazirani, 1986).** Let $R \subseteq \Sigma^* \times \Sigma^*$ be a polynomially balanced, polynomial-time decidable relation (where every $y \in R(x)$ has length $l_R(x) = \mathrm{poly}(|x|)$) that is *self-reducible* in the sense of Jerrum, Valiant, and Vazirani: there exist polynomial-time computable functions $\sigma(x) = O(\log |x|)$ (with $\sigma(x) > 0$ whenever $l_R(x) > 0$) and $\psi(x, w)$ (mapping $x$ and $w \in \Sigma^{\sigma(x)}$ to a reduced instance $x_w = \psi(x, w)$ with $|x_w| \le |x|$ and $l_R(x_w) = l_R(x) - \sigma(x)$) such that every witness $y \in R(x)$ decomposes uniquely as $y = w \cdot u$ with $|w| = \sigma(x)$ and $u \in R(x_w)$ (and conversely $w \cdot u \in R(x)$ whenever $u \in R(x_w)$). Then the following two statements are equivalent:

1. There exists a fully polynomial-time randomized approximation scheme (FPRAS) computing $|R(x)|$ to within relative error $1 \pm \varepsilon$ with probability at least $3/4$ in time $\mathrm{poly}(|x|, \varepsilon^{-1})$.
2. There exists a fully polynomial-time almost-uniform sampler (FPAUS) that, on input $(x, \delta)$ with $R(x) \neq \emptyset$, outputs a witness $y \in R(x)$ whose distribution has total variation distance at most $\delta$ from the uniform distribution on $R(x)$ in time $\mathrm{poly}(|x|, \log(\delta^{-1}))$.

## Depends on

- [Polynomial-time computable functions](../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [Polynomial time on multi-tape machines](../complexity-classes/time-and-space-classes-on-multi-tape-machines/p.md)

## Proof depends on

- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Expansion

Add planned definition pages for JVV self-reducible relations, FPRAS for counting functions $x \mapsto |R(x)|$, and FPAUS in total variation distance. Prove both reductions (Jerrum, Valiant, and Vazirani, 1986; Jerrum, 2003, Chapter 3): (1) FPAUS $\Rightarrow$ FPRAS by decomposing $|R(x)|^{-1}$ as a telescoping product of branching ratios $|R(x_{w_i})| / |R(x_i)|$ along a root-to-leaf path of length $\le l_R(x)$ choosing at each step a prefix $w_i \in \Sigma^{\sigma(x_i)}$ of empirical frequency $\ge 1 / (2 |\Sigma|^{\sigma(x_i)}) = 1/\mathrm{poly}(|x|)$, estimating each ratio by empirical frequencies from the sampler with Chernoff/Chebyshev concentration; (2) FPRAS $\Rightarrow$ FPAUS by walking down the self-reducibility tree choosing prefix $w$ with probability proportional to the FPRAS estimate of $|R(x_w)|$ and bounding cumulative total variation error.

## Sources

- M. R. Jerrum, L. G. Valiant, and V. V. Vazirani, "Random generation of combinatorial structures from a uniform distribution", *Theoretical Computer Science* 43 (1986), 169–188.
