# Weighted compatibility on balanced rectangles

There exist real $L,C_0>0$ and $m_0>1$ with the following property. Take $n=2^d$ for a natural $d$ and natural $A,D$ with $AD=n$ (so $A$ and $D$ are powers of two), and set $m=\sqrt n$ and $\theta=1-L/\log m$. Assume $m\ge m_0$, $\theta>0$, and $m/2\le A,D\le2m$. Give each row a permutation $r_i$ of the $D$ columns, each column a permutation $c_k$ of the $A$ rows, and nonnegative weights $w_i,v_k$ respectively on these finite groups. Call the pair compatible if for every original column $j$ the map $i\mapsto c_{r_i(j)}(i)$ is injective. Under independent uniform row and column permutations,

$$
\frac{(AD)!}{(D!)^A(A!)^D}\,\mathbb E\left[\mathbf 1_{\rm compatible}\prod_i w_i(r_i)\prod_k v_k(c_k)\right]
\le e^{C_0 n^{54/100}}\prod_i(\mathbb E w_i^{1/\theta})^\theta\prod_k(\mathbb E v_k^{1/\theta})^\theta.
$$

The expectations on the right are the separate uniform group means.

**Conventions.** Use row and column permutation choices, the injectivity test in the original columns, and the exact factorial normalization and power means.

## Remarks

The source is an unrefereed preprint.

## Depends on

The statement uses the explicit definitions given above.

## Proof outline

The weighted counting comparison for the compatibility event, with a near-$1$ exponent and a sublinear explicit exponential loss uniform in the two balanced side lengths.

Separate the counting and norm inequalities, then check the marginal weighting step for arbitrary nonnegative weights, including zeros. The result is only the weighted compatibility bound, not a uniform regular moment or rank bound.

## Sources

- OpenAI, *Compatibility entropy and the spectrum of a Thorp sweep*, preprint, September 26, 2026, openai/math at commit 3344da59991ed94f9ba711217b29c1d760badfa6, [paper.pdf](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Compatibility-entropy-and-the-spectrum-of-a-Thorp-sweep-September-26-2026/paper.pdf): Section 1, Theorem 1.1 and equation (1), in the setting $n=2^d$ of Section 1.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
