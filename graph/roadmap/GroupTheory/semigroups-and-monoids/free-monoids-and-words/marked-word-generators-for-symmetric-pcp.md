# Marked-word generators for a symmetric correspondence instance

Write $\Sigma=\{0,1\}$ and $\Delta=\{0,1,2,3\}$, with the four symbols distinct. Let $((u_i,v_i))_{i=0}^{k-1}$ enumerate a symmetric Post correspondence instance over $\Sigma$ without repetitions, where $k\ge 1$. Choose distinct binary words $c_0,\ldots,c_{k-1}$ of length $h=\max\{1,\lceil\log_2 k\rceil\}$. Write $\varepsilon$ for the empty word. The marked-word generator set in $\Sigma^*\times\Delta^*$, where multiplication concatenates the two coordinates separately, is

$$
\Gamma=\{(\varepsilon,2)\}\cup\{(u_i,2c_i),(u_i,2c_i3),(v_i,c_i2),(v_i,c_i3):0\le i<k\}.
$$

Here juxtaposition in a word denotes concatenation, and $2$ and $3$ denote individual letters of $\Delta$.

## Depends on

- [Symmetric Post correspondence problem](symmetric-post-correspondence.md)
- [Word](../decision-problems-in-semigroups/word.md)

## Proof depends on

None.

## Sources

- J.-C. Birget and A. L. Talambutsa, "The symmetric Post correspondence problem, and errata for the freeness problem for matrix semigroups", International Journal of Algebra and Computation 32 (2022), 1261–1274, doi:10.1142/S0218196722500540; arXiv:2112.02408v2, Section 3.1, Table 1 and preceding index coding, pp. 4–5; Section 3.2, Lemma 3.2, p. 7.
