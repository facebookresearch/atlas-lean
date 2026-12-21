# Marton's divergence minimizes a conditional mismatch cost

For two laws $p,q$ on one
finite alphabet, choose a joint law of $X,Y$ having these respective marginals. The least
value of $E[\Pr(X\ne Y\mid Y)^2]$ is $\sum_y (q_y-p_y)_+^2/q_y$, where $u_+=\max(u,0)$
and a letter of zero $q$-mass contributes zero. There is an optimal coupling assigning
$\min(p_y,q_y)$ to each diagonal cell simultaneously.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §7.13, Remark 7.15, p. 151, states the infimum formula for Marton’s divergence. Exercise I.44(a), p. 183, suggests the coupling from the proof of Theorem 7.7(b), pp. 122–123. This formalization verifies that this coupling attains the finite sum, including at zero-mass letters. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
