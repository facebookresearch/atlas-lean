# Remote logarithmic prediction and the information bottleneck

Let $X,Y$ have a positive joint law on finite nonempty alphabets. A finite message $W$ is
sampled using only $Y$, by a positive stochastic encoder; a decoder reports a positive law
on $X$ given $W$. For any real budget on $I(Y;W)$ and threshold $d$, expected log loss at most
$d$ is feasible exactly when an encoder within budget has $I(X;W)\ge H(X)-d$. This equivalence
holds for each fixed finite message alphabet. For every such encoder, its posterior
report attains loss $H(X)-I(X;W)$; any other report pays the mean posterior-to-report KL
in addition. Entropy, information and loss use natural logarithms.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part V, Exercise V.20(a), p. 549. The exercise asks for the noisy-source block log-loss infimum via the information bottleneck curve. The positive finite-channel feasibility equivalence at one observation and the exact report-dependent excess in nats are proved here, not tensorization or an operational coding result. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
