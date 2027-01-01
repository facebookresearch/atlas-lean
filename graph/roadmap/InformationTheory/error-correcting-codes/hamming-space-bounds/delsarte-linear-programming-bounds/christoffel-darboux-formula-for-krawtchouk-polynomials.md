# Christoffel–Darboux formula for binary Krawtchouk polynomials

For words of length $n$,
let $K_k(x)=\sum_{j=0}^{k}(-1)^j\binom{x}{j}\binom{n-x}{k-j}$ be the binary Krawtchouk
polynomial of degree $k$. For distinct real arguments $x,y$ and integers $0 ≤ t < n$, the sum of
$K_k(x)K_k(y)/\binom{n}{k}$ from $k=0$ through $t$ equals
$(t + 1)(K_{t+1}(x)K_t(y)-K_t(x)K_{t+1}(y))/(2\binom{n}{t}(y - x))$.
The normalization is $K_k(0)=\binom{n}{k}$.

## Sources

- [R. J. McEliece, E. R. Rodemich, H. Rumsey, Jr. and L. R. Welch, *New upper bounds on the rate of a code via the Delsarte–MacWilliams inequalities* (Appendix A, (A.16), p. 164)](<https://doi.org/10.1109/TIT.1977.1055688>), for this identity, written there as $K_{j+1}(x)K_j(y)-K_j(x)K_{j+1}(y) = \frac{2(y-x)}{j+1}\binom{n}{j}\sum_{k=0}^{j} K_k(x)K_k(y)/\binom{n}{k}$, for the Krawtchouk polynomials of (A.1) and (A.3), p. 163, with $K_j(0)=\binom{n}{j}$ by (A.8), p. 163; the source obtains it from the general Christoffel–Darboux formula (A.15), p. 164. The proof here is derived from the three-term recurrence $(k+1)K_{k+1}(x) = (n-2x)K_k(x) - (n-k+1)K_{k-1}(x)$, which is (A.13), p. 163.
- [NIST, *Digital Library of Mathematical Functions* ((18.2.12) in §18.2(v), and Table 18.19.1)](<https://dlmf.nist.gov/>), for the general Christoffel–Darboux formula for $x \ne y$ and the orthogonality data of the Krawtchouk polynomials $K_n(x;p,N)$; the binary polynomials here are the case $p = 1/2$, $N = n$, multiplied by $\binom{n}{k}$.
- [V. I. Levenshtein, *Krawtchouk polynomials and universal bounds for codes and designs in Hamming spaces*](<https://doi.org/10.1109/18.412678>), for the binary Krawtchouk polynomials and this formula (not read; unverified).
