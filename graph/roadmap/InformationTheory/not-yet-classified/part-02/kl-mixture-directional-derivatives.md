# First variation of KL divergence along a mixture

On a finite alphabet let
$R_t=(1-t)Q+tP$. When $P$ is supported on the support of $Q$, $D(R_t\Vert Q)$ has right
derivative zero at $t=0$. In the opposite order, the right derivative of $D(Q\Vert R_t)$
is the mass that $P$ gives to the zero atoms of $Q$; it vanishes exactly under support
inclusion. Divergences are in nats. The half-interval $[0,1/2]$ specifies a right neighborhood
on which all the divergences being differentiated are finite.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §2.6.1, Proposition 2.20 and (2.29), pp. 36–37, for the vanishing right derivatives; the explicit reverse derivative is computed here for finite alphabets. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
