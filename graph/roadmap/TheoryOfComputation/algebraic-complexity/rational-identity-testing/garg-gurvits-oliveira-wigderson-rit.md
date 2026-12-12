# Garg–Gurvits–Oliveira–Wigderson: deterministic noncommutative rational identity testing

Garg, Gurvits, Oliveira and Wigderson proved that Gurvits' operator scaling algorithm decides in deterministic polynomial time whether a symbolic matrix in noncommuting variables has full noncommutative rank.

**Theorem (Garg–Gurvits–Oliveira–Wigderson, 2020).** Let $A_1, \ldots, A_m \in \mathbb{Z}^{n \times n}$ have integer entries of absolute value at most $M \ge 1$ (bit size $b = \lceil\log_2(M+1)\rceil$), let $L = \sum_{i=1}^{m} x_i A_i$ be the symbolic matrix in noncommuting variables, and let $T(X) = \sum_i A_i X A_i^{\mathsf{T}}$ and $T^*(X) = \sum_i A_i^{\mathsf{T}} X A_i$ act on real symmetric $n \times n$ matrices. Write $\mathrm{ds}(T) = \operatorname{tr}\bigl[(T(I) - I)^2\bigr] + \operatorname{tr}\bigl[(T^*(I) - I)^2\bigr]$. Then:

1. $L$ has full noncommutative rank (is invertible over the free skew field) if and only if $T$ is rank non-decreasing, that is, $\operatorname{rank} T(X) \ge \operatorname{rank} X$ for every positive semidefinite $X$.
2. (Algorithm G, exact arithmetic.) Consider the procedure: if $T(I)$ or $T^*(I)$ is singular, output "rank decreasing"; otherwise alternately apply the left normalization $A_i \mapsto T(I)^{-1/2} A_i$ (after which $T(I) = I$) and the right normalization $A_i \mapsto A_i T^*(I)^{-1/2}$ (after which $T^*(I) = I$), for $t = O\bigl(n^2\log(Mmn)\bigr)$ steps, and output "rank non-decreasing" if and only if some normalized operator satisfies $\mathrm{ds} \le 1/(6n)$. This procedure is correct: any operator obtained from $T$ by such scalings with $\mathrm{ds} < 1/n$ (in particular $\le 1/(6n)$) certifies that $T$ is rank non-decreasing (Gurvits' criterion), and if $T$ is rank non-decreasing, the threshold $1/(6n)$ is reached within $t$ steps.
3. (Algorithm G′, finite precision.) Run the same loop with intermediate matrices rounded to a number of bits polynomial in $n$, $b$ and $\log m$, as specified in §4.2 of the source, for a number of steps $O(n^2\log(Mmn))$ chosen so that, for a rank non-decreasing $T$, the exact iterates reach $\mathrm{ds} \le 1/(12n)$; compute each $\mathrm{ds}$ to within an additive $1/(12n)$, and output "rank non-decreasing" if and only if some observed value is at most $1/(6n)$. An observed value at most $1/(6n)$ implies a true value at most $1/(4n) < 1/n$, and a true value at most $1/(12n)$ produces an observed value at most $1/(6n)$. This decides whether $L$ has full noncommutative rank in deterministic time polynomial in $n$, $m$ and $b$.

## Expansion

Part 1 combines the characterization of noncommutative rank by shrunk subspaces with the observation that a shrunk subspace of $L$ is exactly a subspace witnessing rank decrease of $T$. If $T^*(I) = \sum_i A_i^{\mathsf T}A_i$ is singular, the $A_i$ have a common right kernel vector $v$, and $X = vv^{\mathsf T}$ has rank $1$ while $T(X) = 0$. If $T(I) = \sum_i A_iA_i^{\mathsf T}$ is singular, the images of all $A_i$ lie in a common hyperplane, so $\operatorname{rank} T(I) < n = \operatorname{rank} I$. (A common left kernel need not be a common right kernel: for the pair $(E_{11}, E_{12})$ in dimension two, $e_2^{\mathsf T}$ annihilates both from the left while no nonzero vector annihilates both from the right.) Either way $T$ is rank decreasing, which justifies the first test. For the main loop the progress measure is the capacity $\mathrm{cap}(T) = \inf_{X \succ 0} \det T(X)/\det X$ of the right-normalized operator. Three facts are combined. First, the capacity of an operator with $T^*(I) = I$ is at most $1$. Second, by Lemma 5.2 of the source, each normalization step applied to an operator whose $\mathrm{ds}$ exceeds $1/(6n)$ multiplies the capacity by at least $\exp(1/(36n))$, a factor that depends on $n$ and is not bounded away from one uniformly. Third, by Theorem 2.20 of the source, for a rank non-decreasing operator given by $m$ integral matrices with entries of absolute value at most $M$, the capacity of the appropriately (right-)normalized operator satisfies $\log(1/\mathrm{cap}) = O(n\log(Mmn))$, proved via degree bounds for invariants of the left–right action. Theorem 2.14 of the source is the convergence theorem conditional on such a capacity lower bound: combined with the per-step gain it shows that, if $T$ is rank non-decreasing, $\mathrm{ds} \le 1/(6n)$ is reached within $36n \cdot O(n\log(Mmn)) = O(n^2\log(Mmn))$ steps. Conversely, Gurvits' criterion shows that $\mathrm{ds} < 1/n$ forces rank non-decrease (an approximately doubly stochastic operator cannot shrink a subspace). For Algorithm G′, the same analysis with target $1/(12n)$ fixes the step budget, and the rounding analysis of §4.2 shows that polynomial-precision arithmetic keeps each computed $\mathrm{ds}$ within $1/(12n)$ of the exact value, which justifies the observed threshold $1/(6n)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Completely positive maps, rank non-decreasing operators, normalizations and the capacity functional.
- Noncommutative rank, the free skew field and shrunk subspaces.
- The bound $\mathrm{cap} \le 1$ for normalized operators, the per-step capacity increase (Lemma 5.2), the capacity lower bound $\log(1/\mathrm{cap}) = O(n\log(Mmn))$ for rank non-decreasing integral operators (Theorem 2.20), via degree bounds for invariants of the left–right action, and the conditional convergence theorem (Theorem 2.14).
- Gurvits' criterion that $\mathrm{ds} < 1/n$ implies rank non-decrease, and the finite-precision analysis of Algorithm G′ (§4.2).

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Garg, L. Gurvits, R. Oliveira and A. Wigderson, "Operator scaling: theory and applications", Foundations of Computational Mathematics 20(2) (2020), 223–290, [doi:10.1007/s10208-019-09417-z](https://doi.org/10.1007/s10208-019-09417-z) (Algorithm G and its correctness and running-time theorem; Theorem 2.14 (convergence conditional on a capacity lower bound), Theorem 2.20 (capacity lower bound $\log(1/\mathrm{cap}) = O(n\log(Mmn))$), Lemma 5.2 (per-step capacity increase) and §4.2 (Algorithm G′ with finite precision)).
