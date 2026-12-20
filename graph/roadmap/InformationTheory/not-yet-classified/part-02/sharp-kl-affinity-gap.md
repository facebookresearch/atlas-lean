# Sharp relative-entropy lower bound at fixed Hellinger affinity

For two laws $P,Q$ on a finite nonempty alphabet, with $Q$ positive everywhere, set
$B=\sum_i\sqrt{P_iQ_i}$ and $R_i=\sqrt{P_iQ_i}/B$. Then $D(P\Vert Q)+2\log B=2D(P\Vert R)$.
Consequently $D(P\Vert Q)\ge-2\log B$, with equality exactly when $Q_i=B^2P_i$ on the
support of $P$: the first law is the second conditioned on this support. Every affinity
strictly between zero and one attains the lower bound already on two outcomes. Logarithms
are natural, and zero target masses make zero contributions.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §7.1, (7.5), p. 117, and §7.6, (7.33), p. 132, give the affinity bound and its binary sharpness. This formalization proves the exact divergence remainder and characterizes all equality cases under the stated positivity assumption. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
