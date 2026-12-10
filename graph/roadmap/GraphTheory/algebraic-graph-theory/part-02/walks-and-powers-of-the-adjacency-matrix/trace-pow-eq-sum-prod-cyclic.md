# Trace of a matrix power $A^n$, $n \ge 1$, as a sum over closed walks

Let $A$ be a square
matrix over a commutative semiring, indexed by a finite type $\alpha$, and let $n \ge 1$. Then

$$\operatorname{tr}(A^n) = \sum_{f} \prod_{j=0}^{n-1} A_{f(j)\, f(j+1)},$$

where $f$ runs over all sequences $f : \{0, \dots, n-1\} \to \alpha$ and the index $j + 1$ is read
modulo $n$; each summand is the weight of the closed walk $f(0), f(1), \dots, f(n-1), f(0)$.

Stanley states this for the adjacency matrix $A$ of a finite digraph $D$ whose edge weights lie in
a commutative ring, as $C_D(n) = \operatorname{tr} A^n$ for the total weight $C_D(n)$ of the
closed walks of length $n$.

## Sources

- R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed. (2012), Section 4.7.1, Theorem 4.7.1 and the proof of Corollary 4.7.3 ($C_D(n) = \operatorname{tr} A^n$).
