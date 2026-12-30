# Square identity for the Boolean block squaring chain

Let $n,k$ be positive integers and $\epsilon>0$ a real number. In the real polynomial ring on distinct indeterminates $w_{ij}$ for $1\le i\le n$ and $1\le j\le 2k$, put $Y_i=\sum_{j=1}^{2k}w_{ij}-k$, $a=\sqrt{\epsilon/n}$, and $b_i=(n/(4\epsilon))^{(2^i-1)/2}$. Then the following polynomial identity holds, with an empty sum interpreted as zero:

$$
\sum_{i=1}^{n}(a-b_iY_i)^2=\epsilon-Y_1+\sum_{i=1}^{n-1}b_i^2(Y_i^2-Y_{i+1})+b_n^2Y_n^2.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Prasad Raghavendra and Benjamin Weitz, "On the Bit Complexity of Sum-of-Squares Proofs", ICALP 2017, doi:10.4230/LIPIcs.ICALP.2017.80, §5.1, display (*), p. 80:10, and §5.2, Boolean block substitution, p. 80:11.
