# Finite-sample downward bias of the empirical Shannon entropy

Draw $n>0$ independent samples from a law $p$ on its finite support of size $k$. Write $u$
for the histogram divided by $n$ and $H(u)=-\sum_i u_i\log u_i$, taking zero terms as zero.
Then $H(p)-E H(u)=E D(u\Vert p)$, with divergence in nats. In particular the plug-in entropy
underestimates on average, and its downward bias is at most $\log(1+(k-1)/n)$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §7.9, Corollary 7.18, (7.58), and discussion after Remark 7.9, pp. 137–138. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
