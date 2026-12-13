# Permutation verification in the Impagliazzo–Rudich oracle

For each positive integer $n$, fix a permutation $\pi_n$ of the $n$-bit strings. Its verification oracle takes two $n$-bit strings and returns a bit:

$$
V_{\pi_n}(x,y)=\begin{cases}1&\text{if }\pi_n(x)=y,\\0&\text{otherwise.}\end{cases}
$$

In the construction presented by Wee, the algorithms have access to these verification predicates and to a PSPACE oracle. A query to $V_{\pi_n}$ checks a proposed pair; it does not return the value $\pi_n(x)$. The separation uses a particular choice of the permutations, not every sequence of permutations.

## Depends on

- [Polynomial space for decision problems](../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

None.

## Sources

- H. Wee, *Finding Pessiland*, TCC 2006, §3, verification oracle and Construction 1 (Impagliazzo–Rudich). <https://www.cs.columbia.edu/~hoeteck/pubs/pessiland-tcc06.pdf>
