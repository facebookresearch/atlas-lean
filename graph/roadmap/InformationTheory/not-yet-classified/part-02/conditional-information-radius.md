# Conditional capacity is an information radius over output kernels

A channel sends each input $a$ to a positive joint law of a side observation $b$ and an output
$c$, on finite nonempty alphabets. For a positive conditional reference $K(c\mid b)$, measure
each row's divergence from its own side marginal times $K$. If an input law $w$ maximizes
$I(A;C\mid B)$, the smallest possible largest row divergence equals that conditional mutual
information in nats. A minimizing kernel is the conditional output law induced by $w$. The
maximizing input itself may have zero weights.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part I, Exercise I.11, p. 176, asks for the conditional radius identity and the optimizer obtained by disintegration when capacity is finite and attained. The positive finite-channel result with stochastic reference rows and natural logarithms is proved here, conditional on the given maximizing input. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
