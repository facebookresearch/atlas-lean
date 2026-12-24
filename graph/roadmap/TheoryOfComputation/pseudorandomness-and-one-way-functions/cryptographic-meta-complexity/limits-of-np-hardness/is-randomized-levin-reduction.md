# Randomized Levin reductions with $\epsilon$-error

Let $(R^1_Y, R^1_N)$ and
$(R^2_Y, R^2_N)$ be pairs of relations on bitstrings with $R^1_Y \subseteq R^1_N$ and
$R^2_Y \subseteq R^2_N$, let $\epsilon$ be a real number, and let $\ell$ and $m$ be polynomials with
natural-number coefficients. Functions $f(x; r_1)$, $g(x, w; r_1)$ and $h(x, w'; r_1, r_2)$ of
bitstrings, where $f$ uses randomness $r_1 \in \{0,1\}^{\ell(|x|)}$, $g$ and $h$ see $r_1$, and $h$
uses extra randomness $r_2 \in \{0,1\}^{m(|x| + |w'|)}$, form a randomized Levin reduction with
$\epsilon$-error from $(R^1_Y, R^1_N)$ to $(R^2_Y, R^2_N)$ when $f$, $g$ and $h$ are polynomial-time
computable as functions of all their arguments and
* for every $(x, w) \in R^1_Y$, with probability at least $1 - \epsilon$ over a uniformly random
  $r_1 \in \{0,1\}^{\ell(|x|)}$, both $(f(x; r_1), g(x, w; r_1)) \in R^2_Y$ and, for every
  bitstring $w'$ with $(f(x; r_1), w') \in R^2_N$,
  $\Pr_{r_2}[(x, h(x, w'; r_1, r_2)) \in R^1_N] \ge 1 - \epsilon$ for a uniformly random
  $r_2 \in \{0,1\}^{m(|x| + |w'|)}$; and
* for every bitstring $x \notin L(R^1_N)$, $\Pr_{r_1}[f(x; r_1) \in L(R^2_N)] \le \epsilon$ for a
  uniformly random $r_1 \in \{0,1\}^{\ell(|x|)}$,

where $L(R) = \{x : \exists w,\ (x, w) \in R\}$. The probability of an event over a uniformly
random $r \in \{0,1\}^n$ is the number of such $r$ in the event divided by $2^n$. No condition is
placed on $\epsilon$.

## Sources

- Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia", *39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024, https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Definition 10). The source does not fix the lengths of $r_1$ and $r_2$.
