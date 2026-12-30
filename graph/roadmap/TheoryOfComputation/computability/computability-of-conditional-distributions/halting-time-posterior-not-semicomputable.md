# Halting-time posterior atom probabilities are not semicomputable on large sets

Let $(\mathsf X,\mathsf N)$ be the halting-time mixture, and let $\mu=\Pr_{\mathsf X}$ be the law of the observation. For a function $f:[0,1]\to\mathbb R$ and a subset $D\subseteq[0,1]$, lower semicomputability on $D$ means that the strict superlevel sets $\{x\in D:f(x)>q\}$ are intersections of $D$ with computably enumerable open sets of $[0,1]$, uniformly in the rational threshold $q$. Upper semicomputability is the analogous condition for the strict sublevel sets $\{x\in D:f(x)<q\}$.

**Proposition.** For every measurable $D\subseteq[0,1]$ with $\mu(D)>5/6$, every $k\in\mathbb N=\{0,1,\ldots\}$, and every version of the map $x\mapsto\Pr[\mathsf N=k\mid\mathsf X=x]$, that map is neither lower nor upper semicomputable on $D$.

## Depends on

- [Almost computability on Polish spaces](almost-computability-on-polish-spaces.md)
- [Regular conditional distribution (kernel form)](../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [The halting-time mixture](halting-time-mixture.md)

## Proof depends on

- [The halting-time posterior is almost continuous](halting-time-posterior-almost-continuous.md) — supplies the normalized posterior formula.
- [Halting is undecidable](../undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Proof sketch

Write $\lambda$ for Lebesgue measure on $[0,1]$. The hypothesis implies $\lambda(D)>3/4$: a finite-time likelihood is $4/3$ on a set of Lebesgue measure $1/2$ and $2/3$ elsewhere, so it assigns mass at most $5/6$ to any set of Lebesgue measure at most $3/4$. The uniform likelihood also satisfies this bound, which therefore passes to the mixture. Remove the dyadic points and the null disagreement set with the Bayes version from $D$; this preserves its measure.

Write $p_{h(n)}$ for the likelihood at index $n$, $\pi_n=4\cdot5^{-n-1}$ for its prior weight, and $g=\sum_{n\ge0}\pi_np_{h(n)}$ for the observation density. For each fixed $k$, the numerator $\pi_kp_{h(k)}$ of its Bayes probability is positive and computable on the nondyadic points, although these algorithms need not be uniform in $k$. Thus semicomputability of that probability in either direction would make $g$ semicomputable in the opposite direction.

Set $a_n(x)=3p_{h(n)}(x)\in\{2,3,4\}$. The base-five sum $\sum_{n\ge0}a_n(x)5^{-n}$ is $15g(x)/4$; let $s_\ell(x)=\sum_{n\ge0}a_{n+\ell}(x)5^{-n}$ for each $\ell\in\mathbb N$. The tail after the leading digit is between $1/2$ and $1$. If $g$ were lower semicomputable, test $s_\ell>13/4$; if upper semicomputable, test $s_\ell<17/4$. In either case the test holds on all of $D$ if machine $M_\ell$ does not halt, and on at most a set of Lebesgue measure $1/2$ within $D$ if it does halt. The computably enumerable open set implementing the test therefore has Lebesgue measure greater than $3/4$ in the nonhalting case and less than $3/4$ in the halting case, since $\lambda([0,1]\setminus D)<1/4$.

Run the machine and the lower approximation of that open set's measure in parallel. Either observe halting or detect measure greater than $3/4$, thereby deciding which case holds. After this decision, $a_\ell$ is computable on $D$: it is constant in the nonhalting case, and in the halting case its step is found by simulation and the corresponding binary digit is computable there. Subtracting this leading digit and multiplying by five gives $s_{\ell+1}$ with the same semicomputability. Iteration would decide the halting problem.

## Sources

- N. L. Ackerman, C. E. Freer, and D. M. Roy, “On the Computability of Conditional Probability,” *Journal of the ACM* 66(3), Article 23 (2019), <https://doi.org/10.1145/3321699>. In arXiv v4, <https://arxiv.org/html/1005.3014v4#S7>: Proposition 7.5 and equations (61)–(65); Section 4, equation (31), for lower semicomputability on a subset.
