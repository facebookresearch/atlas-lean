# Jerrum–Valiant–Vazirani theorem: equivalence of approximate counting and almost-uniform sampling

For any self-reducible $\mathsf{NP}$ search relation, approximate counting is polynomial-time equivalent to almost-uniform random sampling.

**Theorem (Jerrum, Valiant, and Vazirani, 1986, Theorems 6.3 and 6.4).** Let $R \subseteq \Sigma^* \times \Sigma^*$ be a polynomial-time decidable $p$-relation that is *self-reducible* in the sense of Jerrum, Valiant, and Vazirani (§6, pp. 180–181): there exists a polynomial-time computable witness-length function $g : \Sigma^* \to \mathbb{N}$ such that $(x, y) \in R \implies |y| = g(x)$, together with polynomial-time computable functions $\sigma : \Sigma^* \to \mathbb{N}$ and $\psi : \Sigma^* \times \Sigma^* \to \Sigma^*$ satisfying $\sigma(x) = O(\log |x|)$, $g(x) > 0 \implies \sigma(x) > 0$, $|\psi(x, w)| \le |x|$, and $g(\psi(x, w)) = g(x) - \sigma(x)$ for $|w| = \sigma(x)$, such that for every $y = w \cdot u$ with $|w| = \sigma(x)$, $(x, w \cdot u) \in R \iff (\psi(x, w), u) \in R$. Let $N_R(x) = |\{y \in \Sigma^* : (x, y) \in R\}|$. Then the following two statements are equivalent:

1. There exists a fully polynomial-time randomized approximation scheme (FPRAS) for $N_R$: a probabilistic Turing machine running in time $\mathrm{poly}(|x|, \varepsilon^{-1})$ that, on input $(x, \varepsilon)$ with $\varepsilon > 0$, outputs a value approximating $N_R(x)$ within ratio $1 + \varepsilon$ with probability at least $3/4$.
2. There exists a fully polynomial-time almost uniform generator for $R$: a probabilistic Turing machine $M$ running in time $\mathrm{poly}(|x|, \log(\varepsilon^{-1}))$ that, on input $(x, \varepsilon)$ with $0 < \varepsilon < 1$, either outputs a string $y \in \Sigma^*$ or halts with no output ($\bot$), such that: (a) there exists a function $\varphi : \Sigma^* \to (0, 1]$ with $\Pr[M(x, \varepsilon) = y] = 0$ for $(x, y) \notin R$ and $(1 + \varepsilon)^{-1} \varphi(x) \le \Pr[M(x, \varepsilon) = y] \le (1 + \varepsilon) \varphi(x)$ for $(x, y) \in R$; and (b) whenever $N_R(x) > 0$, $\Pr[M(x, \varepsilon) \text{ outputs a witness } y \in R(x)] \ge 1/2$ (and when $N_R(x) = 0$, condition (a) ensures $M$ never outputs a witness).

## Depends on

- [Polynomial-time computable functions](../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [Polynomial time on multi-tape machines](../complexity-classes/time-and-space-classes-on-multi-tape-machines/p.md)

## Proof depends on

- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Expansion

Add planned definition pages for JVV self-reducible $p$-relations (with polynomial-time witness length $g$), FPRAS for $N_R$, and fully polynomial-time almost uniform generators (in JVV's pointwise multiplicative-bound and optional-no-output contract). Prove both directions following Jerrum, Valiant, and Vazirani (1986, §6, pp. 180–187): (1) FPRAS $\Rightarrow$ almost uniform generator (Theorem 6.3): prove the median powering lemma (Lemma 6.1, using [multiplicative Chernoff bounds](../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)) and reduce extension counting $\mathrm{Ext}_R(x, w)$ to $N_R$ (Lemma 6.2, Fig. 4); then run the corrected-probability tree walk UGEN (Fig. 1, adapted from Theorem 3.3), which queries the powered $\mathrm{Ext}_R$ estimator with accuracy $1 + 1/m$ and exponentially small failure probability $\delta = \mathrm{poly}(\varepsilon, 2^{-m})$ (hence time $\mathrm{poly}(|x|, \log \varepsilon^{-1})$), carries a scaling parameter $\varphi$ updated by $\varphi / q_b$ at each step, and outputs the reached leaf with probability $\varphi$ (else $\bot$) so that conditioned on all estimator calls succeeding every witness has exact equal probability $\varphi_0$ and overall output probability is $\ge 1/2$, while the failure event perturbs each witness probability by at most $(2m+1)\delta$; (2) almost uniform generator $\Rightarrow$ FPRAS (Theorem 6.4, Fig. 5): at each step make $3t$ generator calls at tolerance $\varepsilon/(11m)$, return $0$ if fewer than $t$ produce a witness, otherwise select a most frequent length-$\sigma(x)$ prefix $w$ (occurring with frequency $\ge |x|^{-c}$), divide the running product by its empirical fraction $a$, and recurse on $\psi(x, w)$.

## Sources

- M. R. Jerrum, L. G. Valiant, and V. V. Vazirani, "Random generation of combinatorial structures from a uniform distribution", *Theoretical Computer Science* 43 (1986), 169–188, Section 6 (pp. 180–187, Fig. 1, Lemmas 6.1–6.2, Theorems 6.3 and 6.4).
