# Boolean block system for repeated squaring

Let $n\ge1$ and take $N=2n^2$ real variables $w_{ij}$, $1\le i\le n$, $1\le j\le2n$, in $n$ blocks of $2n$. Write

$$
Y_i=\sum_{j=1}^{2n}w_{ij}-n\qquad(1\le i\le n).
$$

The *Boolean block system* consists of the quadratic equations

$$
w_{ij}^2-w_{ij}=0\ \text{ for all }i,j,\qquad Y_i^2-Y_{i+1}=0\ \text{ for }1\le i<n,\qquad Y_n^2=0,
$$

with no inequalities, and its objective is the polynomial $r=\tfrac14-Y_1$. The solutions are the $0/1$ assignments with exactly $n$ ones in every block, and $r=\tfrac14$ on each of them.

## Sources

- [Raghavendra and Weitz, *On the Bit Complexity of Sum-of-Squares Proofs*](https://doi.org/10.4230/LIPIcs.ICALP.2017.80), ICALP 2017, article 80, §§5.1–5.2, pp. 80:10–11, for the chain of squares and its substitution by blocks of Boolean variables, with the block size $2n$ and the constant $\tfrac14$ fixed here (not read; unverified).
