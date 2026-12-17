# Sharp relative-entropy contraction for a binary symmetric channel

Flip a bit independently with probability $0\lt d<1$ and write $T(p)=d+(1-2d)p$ for the output
bias at input bias $p$. For any real $c$, the inequality $D(T(p)\Vert T(q))\le cD(p\Vert q)$
holds for every $p\in[0,1]$ and $q\in(0,1)$ exactly when $c\ge(1-2d)^2$. Here $D$ is binary
relative entropy in nats and a zero numerator contributes zero. Neither input law is required
to be the fair bit.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §33.2, Example 33.2, p. 633, for KL divergence. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
