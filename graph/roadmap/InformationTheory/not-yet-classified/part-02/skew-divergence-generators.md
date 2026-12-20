# Convex generators for skew and reversed divergences

Let $P,Q$ be strictly positive laws on a finite alphabet and let $0\le t\le1$. Put
$R=(1-t)Q+tP$. If $f$ is convex on positive reals and $f(1)=0$, the generators for
$D_f(R\Vert Q)$ and $D_f(P\Vert R)$ relative to the original pair $(P,Q)$ are respectively
$f(1-t+tx)$ and $(1-t+tx)f(x/(1-t+tx))$. They are convex on positive reals and vanish at
one. Reversing the laws gives the convex generator $x f(1/x)$. The divergence convention is
$D_f(P\Vert Q)=\sum_i Q_i f(P_i/Q_i)$. The identities also hold for unnormalized positive
weights.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §7.1, Remark 7.3, p. 117, identifies both mixture divergences as f-divergences and gives the reversed generator. This formalization exhibits the two mixture generators and verifies their properties and all three identities for positive weights without normalization. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
