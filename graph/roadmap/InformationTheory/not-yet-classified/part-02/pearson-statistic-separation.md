# Pearson divergence as optimal statistic separation

For probability laws $p,q$ on a
finite alphabet, assume $p$ vanishes wherever $q$ does. Write $C=\sum_x(p_x-q_x)^2/q_x$,
counting common zeros as zero. Among all real statistics $g$, the largest squared difference
of means divided by the variance under $q$ is $C$, taking a zero-variance quotient as zero.
Also $C$ is the maximum of $2E_p g-E_q[g^2]-1$. Both maxima are attained by the likelihood
ratio $g=p/q$ on the support of $q$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §7.13, Example 7.4, (7.90)–(7.91), p. 149, for the two variational identities. For finite laws with $p\ll q$, attainment of both maxima by the likelihood ratio is proved here, taking a quotient with zero variance to be zero. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
