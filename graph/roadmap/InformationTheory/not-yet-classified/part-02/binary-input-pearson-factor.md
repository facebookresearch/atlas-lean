# The Pearson contraction of a binary-input channel is a skew Le Cam divergence

Let a binary-input channel have finite output alphabet and nonnegative probability rows
$P,Q$. Fix a reference input with probability $0\lt b<1$ on the second symbol. For every other
bias $a\in[0,1]$, the output Pearson divergence from the reference output is the input
Pearson divergence times $c=b(1-b)\sum_y (P_y-Q_y)^2/((1-b)P_y+bQ_y)$. Common zero output
cells contribute zero. Thus $c$ is the smallest admissible contraction factor, independent of
$a$, and lies between zero and one.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §33.2, Theorem 33.6(c)–(d), pp. 631–632, for the binary Pearson factor whose optimization over reference laws gives the skew Le Cam characterization. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
