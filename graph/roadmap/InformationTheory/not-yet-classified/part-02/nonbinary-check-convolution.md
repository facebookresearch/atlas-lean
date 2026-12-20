# Fourier factorization of a nonbinary parity-check message

A parity check over a finite field has target syndrome $z$, nonzero target coefficient $h$,
and finitely many other positions with coefficients $a_i$ and independent incoming symbol
laws $p_i$. The outgoing mass for symbol $x$ is the probability that the other weighted
symbols sum to $z-hx$. These masses sum to one. For every complex additive character $C$
(a map sending zero to one and sums to products), the syndrome transform of the outgoing
message is the product of the single-position transforms $\sum_y p_i(y)C(a_i y)$. This
factorization uses the additive group of the field, not a presumed cyclic alphabet.

## Sources

- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003). Normalization of the finite-field check message and the product identity for every additive character are proved here. The statement and proof here are this formalization’s own.
