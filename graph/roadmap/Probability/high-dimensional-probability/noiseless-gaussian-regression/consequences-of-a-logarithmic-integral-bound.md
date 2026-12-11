# Consequences of a logarithmic integral bound

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Let $\mu$ be a measure on a measurable space $A$ and $f\colon A\to[0,\infty]$ a measurable function. For $x\in[0,\infty]$ write $\bar x$ for its real value, with $\bar\infty=0$, and put

$$
\log^+x=\max(\log\bar x,0),\qquad
\log^-x=\begin{cases}+\infty,&x=0,\\ \max(-\log\bar x,0),&x>0,\end{cases}
$$

with $\log0=0$ inside the maxima; thus $x=\infty$ contributes $0$ to both parts. The extended log expectation of $f$ is

$$
\mathbb E_\mu[\log f]=\int\log^+f\,d\mu-\int\log^-f\,d\mu\in[-\infty,\infty],
$$

the difference in the extended reals of two integrals with values in $[0,\infty]$, with $\infty-\infty=-\infty$. Let $R\ge0$ be a real number with

$$
\int\log\bigl(1+\bar f\bigr)\,d\mu\le R.
$$

Then $\log(1+\bar f)$ is $\mu$-integrable with $\int\log(1+\bar f)\,d\mu\le R$, the function $\log^+f$ is $\mu$-integrable, and $\mathbb E_\mu[\log f]\le R$.

## Depends on

None.

## Proof depends on

## Sources

- [Claimed proof of `OAI.CurrentProjection.log_bound_consequences`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/ActualRow.lean#L278-L304), with [`OAI.CurrentProjection.logPositive_le_log_one_add`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/ActualRow.lean#L272-L276); [the definitions of $\log^+$, $\log^-$ and the extended log expectation](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.lean#L133-L140).
- [*Replacing Gaussian observations in memory-constrained inference*, proof of Proposition 3.2, p. 13](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf#page=13): "Since $\log^+x\le\log(1+x)$, the positive logarithmic part is integrable; the negative part may have infinite mean, in which case the extended expectation of $\log p_{\rho_W}$ is $-\infty$ and the upper bound remains valid"; claimed (preprint, 27 Sep 2026).
