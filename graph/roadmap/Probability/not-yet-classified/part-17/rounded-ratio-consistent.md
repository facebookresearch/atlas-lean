# Rounded Ratio

On a probability space let $D_m > 0$ be the deterministic single-copy depth. Let $d_m$ and
$B_m$ be measurable real statistics (contig median depth and estimated baseline, respectively).
For any positive integer $k$, if $d_m / D_m \to k$ and $B_m / D_m \to 1$ in probability, then
the probability that $|d_m / B_m - k| < 1/2$ tends to one, as does the probability that
$\operatorname{round}(d_m / B_m) = k$.
Division is totalized at zero; no separate positivity hypothesis on $B_m$ is needed. Half-integer
ties round upward and are excluded from the first event. Wick et al. (2017), “Multiplicity”,
motivate the depth ratio, not these convergence hypotheses or conclusions; the consistency of
the rounded depth-only rule is derived here.
