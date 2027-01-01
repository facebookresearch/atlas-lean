# Online Boolean matrix-vector multiplication problem (OMv)

In the *online Boolean matrix-vector multiplication* problem (OMv), an algorithm first receives an integer $n$ and an $n \times n$ Boolean matrix $M$. For $n$ rounds $i = 1, \dots, n$, it then receives a Boolean column vector $v_i$ of length $n$ and must output $M v_i$, computed over the Boolean semiring with $\vee$ as addition and $\wedge$ as multiplication, before it receives $v_{i+1}$. Its running time is the total time for preprocessing and all $n$ rounds, in the [word-RAM model](the-word-ram-model.md).

The naive algorithm takes $O(n^2)$ time per round and $O(n^3)$ in total.

## Remarks

Known algorithms improve on the naive bound only by subpolynomial factors, for example Williams's $O(n^3 / \log^2 n)$ algorithm.

## Depends on

- [The word-RAM model](the-word-ram-model.md)

## Sources

- M. Henzinger, S. Krinninger, D. Nanongkai and T. Saranurak, "Unifying and strengthening hardness for dynamic problems via the online matrix-vector multiplication conjecture", *Proceedings of the 47th ACM STOC*, 2015, arXiv:1511.06773, <https://arxiv.org/abs/1511.06773>, Section 1: the definition of OMv, the naive $O(n^3)$ algorithm, and the $O(n^3/\log n)$ and $O(n^3/\log^2 n)$ algorithms.
