# Testing independence after compression is limited by the transmitted information

Let $(X,Y)$ have a positive law on finite nonempty alphabets. Under the competing hypothesis
$X,Y$ are independent with those same marginals. A positive finite-message encoder uses $X$
alone; a randomized test uses just its message $W$ and $Y$. Write $a,b$ for its acceptance
probabilities under the joint and independent laws. The latter law induces exactly the product
of the message and observation marginals. For test probabilities strictly between zero and
one, $a\log(1/b)\le I(W;Y)+h(a)$, where $h$ is binary entropy in nats. The sharper bound
$d(a\Vert b)\le I(W;Y)$ holds as well. A sample block may be treated as a single observation.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §16.5, Theorem 16.6, finite-block converse in its proof, p. 327. The proof compares a compressed independence test against the product of its marginals and gives a block exponent bound using the constant $\log 2$. The finite positive stochastic-encoder version with binary divergence and the acceptance-dependent entropy correction in nats is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
