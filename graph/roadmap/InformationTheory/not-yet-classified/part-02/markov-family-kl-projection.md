# Conditional mutual information is the closest Markov-chain divergence

Fix a strictly positive joint law $p(x,y,z)$ on three finite nonempty alphabets. Among
positive Markov laws of the form $q(x,y)K(z\mid y)$, the smallest $D(p\Vert qK)$ is
$I(X;Z\mid Y)$ in nats. It is attained with $q=p_{XY}$ and $K=p_{Z\mid Y}$. Relative to
this optimum, any competitor pays exactly $D(p_{XY}\Vert q)$ plus the $p_Y$-average of
$D(p_{Z\mid Y}\Vert K)$. Here conditional information is the expectation of the log ratio
$p(x,y,z)p_Y(y)/(p_{XY}(x,y)p_{YZ}(y,z))$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §4.1, (4.6) and its decomposition, p. 69, for positive finite laws. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
