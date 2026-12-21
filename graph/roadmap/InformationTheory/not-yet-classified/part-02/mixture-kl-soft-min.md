# Pairwise KL distances give a logarithmic upper bound on mixture information

For finitely many strictly positive probability vectors $q_i$ on a finite alphabet, let
$w_i>0$ sum to one and $m=\sum_i w_i q_i$. For each strictly positive law $p$,
$D(p\Vert m)\le-\log\sum_i w_i e^{-D(p\Vert q_i)}$. Consequently the mutual information
between a component label of law $w$ and its output is bounded by the $w$-average of these
upper bounds with $p=q_j$. Logs are natural and $D$ denotes relative entropy.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part I, Exercises I.57(a) and I.58, displayed upper bounds, p. 188. The exercises ask for logarithmic mixture bounds and a mutual-information comparison using pairwise divergences. The natural-log upper bounds for finite, strictly positive laws and weights are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
