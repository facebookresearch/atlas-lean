# Independent circle-average increments on disjoint annuli

Let $D$ be a bounded simply connected planar domain with smooth boundary. For its zero-boundary Gaussian free field $h$ with unit logarithmic variance coefficient, put $B(z,t)=h_{e^{-t}}(z)$ using jointly continuous circle averages. Write $U(z,r)$ for the open disk of radius $r$ centered at $z$.

Take $z,w\in D$ and real $t_1<t_2$, $s_1<s_2$ with the closed disks of centers $z,w$ and radii $e^{-t_1},e^{-s_1}$ respectively contained in $D$. Suppose the two annuli

$$
U(z,e^{-t_1})\setminus U(z,e^{-t_2}),\qquad
U(w,e^{-s_1})\setminus U(w,e^{-s_2})
$$

are disjoint. Then the following two processes are independent:

$$
\bigl(B(z,t)-B(z,t_1)\bigr)_{t_1\le t\le t_2},\qquad
\bigl(B(w,s)-B(w,s_1)\bigr)_{s_1\le s\le s_2}.
$$

## Depends on

- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Domain Markov property of the continuum GFF](../gaussian-free-field/continuum-gff-domain-markov-property.md)

## Sources

- X. Hu, J. Miller and Y. Peres, *Thick points of the Gaussian free field*, Ann. Probab. 38 (2010), [arXiv:0902.3842v3](https://arxiv.org/abs/0902.3842v3), §2, p. 8, definition of $B$, and p. 11, Proposition 2.3, last assertion.
