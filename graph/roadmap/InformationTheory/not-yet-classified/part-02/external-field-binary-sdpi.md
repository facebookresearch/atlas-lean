# A positive output tilt preserves the binary symmetric channel's KL contraction bound

Take a bit-flip channel of crossover probability $0\lt d<1$. Multiply the output-zero and
output-one probabilities by arbitrary positive weights $u,v$, then renormalize each input
row. If $T(p)$ is the resulting output bias at input bias $p$, then
$D(T(p)\Vert T(q))\le(1-2d)^2D(p\Vert q)$ for $0\le p\le1$ and $0\lt q<1$. Here $D$ is
Bernoulli relative entropy in nats, with zero mass contributing zero.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §33.10, Lemma 33.23, p. 655, in normalized binary channel coordinates. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
