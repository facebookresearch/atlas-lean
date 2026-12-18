# Independent replicas compute Pearson divergence for a product mixture

Let $Q$ be a probability measure, and let finitely many probability rows have nonnegative,
square-integrable density ratios $L_i$ relative to $Q$. Choose a row once with probabilities
$w_i$, then take $n$ independent draws from that row. The Pearson divergence of this mixture
from $Q^{\otimes n}$ equals $\sum_{i,j}w_iw_j(\int L_i L_j\,dQ)^n-1$. Thus the overlap is
raised to the sample size before averaging over the two independent row choices. This holds
also at $n=0$ and allows zero mixture weights.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part I, Exercise I.48(a), displayed Ingster–Suslina formula, p. 185. The exercise asks for a second-moment identity for a dominated mixture against one reference. The formula with the overlap raised to an arbitrary sample size for repeated observations sharing one latent row is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
