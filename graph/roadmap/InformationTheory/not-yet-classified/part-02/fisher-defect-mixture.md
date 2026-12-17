# Fisher defect in a one-sided mixture expansion

On a finite alphabet let $h_t(x)=\sqrt{P_t(x)}$ for probability laws indexed by $t\ge0$.
Assume each square root has right derivative $v_x$ at zero. Set $J=4\sum_x v_x^2$ and let
$B$ be the sum of $v_x^2$ over cells missing at time zero. The squared Hellinger distance
$\sum_x(h_t-h_0)^2$, divided by $t^2$, tends to $J/4$. For $0\lt e<1$, the Pearson divergence
of $P_t$ from $(1-e)P_0+eP_t$, also divided by $t^2$, tends to
$(1-e)^2(J+(1/e-4)B)$. A cell of zero mass in both laws contributes zero. No positive
lower bound on the starting masses is required. The two algebraic limits also hold for
unnormalized real amplitudes with the stated right slopes.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §7.11, Theorem 7.23, (7.75)–(7.76), p. 143, gives the Hellinger and Pearson expansions for probability densities under the regularity assumptions of Definition 7.21. The finite-sum limits here are proved for arbitrary real amplitudes with right derivatives at zero, without normalization. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
