# KL risk of an empirical channel output

Let the input and output alphabets be finite,
let $p$ be an input law and $K$ a channel, and suppose every output letter has positive mass
$q(y)=\sum_x p(x)K(x,y)$. Write $I=\sum_y\sum_x p(x)(K(x,y)-q(y))^2/q(y)$ for the chi-square
information. Sample $n>0$ input symbols independently from $p$ and average their channel rows.
The expected Pearson divergence of the resulting output law from the population output law is
exactly $I$ divided by $n$. Its expected KL divergence is at most the natural logarithm of one
plus that ratio.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §7.9, Proposition 7.17, (7.54) and its proof, pp. 136–137. Here the alphabets are finite and the marginal output masses are positive. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
