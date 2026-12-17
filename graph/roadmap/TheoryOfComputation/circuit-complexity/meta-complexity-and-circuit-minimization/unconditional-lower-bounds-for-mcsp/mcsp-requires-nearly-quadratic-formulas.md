# MCSP requires nearly quadratic De Morgan formulas

For the size threshold $s(n)=2^{\sqrt{\log n}/2}$, every De Morgan formula computing MCSP on truth tables of length $n$ has size $n^{2-O(1/\sqrt{\log n})}$, nearly matching the best formula lower bounds known for any explicit function.

Let $L(f)$ denote the minimum leaf size of a De Morgan formula computing $f$, and let $\mathrm{MCSP}[s]$ on inputs of length $n$ ask whether the truth table has circuit size at most $s(n)$.

**Theorem (Hirahara–Santhanam).** For $s(n)=n^{1/(2\sqrt{\log n})}=2^{\sqrt{\log n}/2}$, $\mathrm{MCSP}[s]$ requires De Morgan formulas of size $n^{2-O(1/\sqrt{\log n})}$; that is, $L(\mathrm{MCSP}[s])\ge n^{2-O(1/\sqrt{\log n})}$, where $n$ is the input length.

**Key lemma.** If a restriction $\rho:[n]\to\{0,1,*\}$ is computable by a circuit of size $s$ and $V=\rho^{-1}(*)$, then for $f=\mathrm{MCSP}[s]$ one has $L(f|_{\rho})\ge|V|-O(s\log s)$.

## Expansion

The restricted-MCSP lemma gives the lower bound for each restriction with a sufficiently small circuit. Filling all stars with zero gives an accepted truth table. If the restricted predicate ignores $V_0$ among its free coordinates, varying those coordinates gives $2^{|V_0|}$ distinct accepted tables. The counting input is that, for $m\le s$ and $s\ge 2$, at most $2^{O(s\log s)}$ truth tables on $m$ address bits are computed by circuits with at most $s$ wires.

The upper bound on expected restricted formula size requires the Impagliazzo–Meka–Zuckerman shrinkage estimate in Hirahara–Santhanam, Theorem 28: for $r$ independent rounds of $q$-regular $\ell$-wise random restrictions, the estimate is $\mathbb E[L(f|_\rho)]\le c^r p^2L(f)$, with $p=q^r$ and independence order $\ell$ on the scale of $q^{-2}$. The proof must justify the use of the shrinkage estimate in the relevant size range: Lemma 27 assumes a lower bound on formula size, and the induction as written does not check it for each intermediate restricted function.

The argument also requires the sampler cited in the proof of Theorem 26 (Alon–Babai–Itai, Journal of Algorithms, 1986): $O(\ell\log n\log(1/q))$ random bits for the restriction parameters used, with each coordinate computable in time polynomial in the seed length. One must justify the choice of an exactly sampleable $q$ and integral $\ell$ and $r$, and show that hardwiring the seeds and evaluating the rounds gives a restriction circuit of size $\operatorname{poly}(r,\ell,\log n,\log(1/q))$ within the MCSP threshold.

For the final comparison, the composition must retain pairwise independence of the free-coordinate indicators and have survival probability $p$ on the scale $2^{\sqrt{\log_2 n}}/n$, with $r=\Theta(\sqrt{\log_2 n})$. The linked concentration lemma gives at least $pn/2$ free coordinates with probability at least $1/2$ when $pn\ge 8$. With $s=\lfloor 2^{\sqrt{\log_2 n}/2}\rfloor$ and $n=2^m$, the parameter check must ensure $m\le s$ and that the $O(s\log s)$ loss is at most $pn/4$. This yields the lower estimate $pn/8$ for the expectation. Combining it with the shrinkage upper bound in its justified size range gives $L(f)\ge n^{2-O(1/\sqrt{\log_2 n})}$.

## Depends on


- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)
- [Regular random restrictions](regular-random-restrictions.md)

## Proof depends on


- [Chebyshev's inequality](../../../../Probability/moments/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Pairwise independence preserves many free coordinates](free-coordinates-chebyshev-bound.md)
- [Formula leaf lower bound for restricted MCSP](restricted-mcsp-formula-size.md)

## Sources

- Shuichi Hirahara, Rahul Santhanam, "On the Average-Case Complexity of MCSP and Its Variants", *Computational Complexity Conference (CCC)*, 2017, https://doi.org/10.4230/LIPIcs.CCC.2017.7 (Theorem 26, Lemma 29, Theorem 28, Section 4).
