# Pearson cost of hiding a Gaussian shift on one coordinate

Under the null, finitely many coordinates are independent standard normals. Select exactly
one coordinate $j$ with probabilities $w_j$, and shift its mean by $t_j$ without changing
any variance. For the resulting Gaussian mixture $P$ and null product $Q$, the Pearson
divergence is $\sum_j w_j^2(\exp(t_j^2)-1)$. Thus a common shift $t$ hidden uniformly
among $d>0$ coordinates costs $(\exp(t^2)-1)/d$. The shift signs and zero weights are
unrestricted. Here the Pearson divergence is $\int(dP/dQ-1)^2\,dQ$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part VI, Exercise VI.14(b), p. 667, asks for the Pearson divergence of the uniform mixture of equal single-coordinate shifts. The product-density calculation with nonuniform weights and different real shifts, and its uniform specialization, are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
