# Calibrating the exponential variational bound for relative entropy

On a finite alphabet let $P$ be a law and $Q$ a strictly positive law. Fix a real score $g$
and set $Z=\sum_x Q_x e^{g_x}$. Among shifts $g+a$, the exponential score
$E_P(g+a)-E_Q e^{g+a}+1$ has unique maximizer $a=-\log Z$, with value $E_P g-\log Z$.
Its shortfall from $D(P\Vert Q)$ is exactly $D(P\Vert R)$ for $R_x=Q_xe^{g_x}/Z$. Thus
calibration makes the score tight precisely when the tilted law $R$ equals $P$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §7.13, Example 7.6 and Theorem 7.27, (7.92)–(7.95), pp. 150–151, gives the variational scores and the optimization over shifts. The proof of Theorem 4.6, p. 72, gives the gap as KL to the tilted law. This formalization computes the unique optimal shift for a fixed finite score and characterizes when its calibrated value equals KL. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
