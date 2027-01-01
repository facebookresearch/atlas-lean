# Last-position recurrence for the Fibonacci polynomial

For an integer $N\ge2$ and indeterminates $w_1,\ldots,w_N$, let $F_j$ sum the weight products for subsets without consecutive positions in the first $j$ places, with $F_0=1$. Then

$$
F_N(w_1,\ldots,w_N)=F_{N-1}(w_1,\ldots,w_{N-1})+w_NF_{N-2}(w_1,\ldots,w_{N-2}).
$$

## Depends on

- [The Fibonacci polynomial of a row of weights](the-fibonacci-polynomial-of-a-row.md)

## Proof depends on

- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md) for splitting the sum according to the last position.

## Sources

- Andrei Zelevinsky, [*Semicanonical basis generators of the cluster algebra of type $A_1^{(1)}$*](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v14i1n4/pdf), [*Electronic Journal of Combinatorics* **14** (2007), no. 1, N4](https://doi.org/10.37236/1005), §3, (9), p. 3; see also (3), p. 2.
