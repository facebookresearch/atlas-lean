# Finding a zero by interval boundedness

For the problem $\mathrm{IVT}$ of finding a zero of a continuous function $f:[0,1]\to\mathbb R$ with $f(0)f(1)<0$, and interval boundedness $\mathrm B_I$ on one-sided real names, $\mathrm{IVT}\le_{sW}\mathrm B_I$.

## Proof sketch

Start with $q_0=0$ and $r_0=1$. At stage $n+1$, search for at most $n$ time steps for rational pairs $q_n<u<v<r_n$ with $f(u)f(v)<0$. Among the pairs found, take one with the smallest $v-u$ as the next bracket; if none is found, keep the current bracket. Brattka and Gherardi show that for $y=\sup_n q_n$ and $z=\inf_n r_n$ the whole interval $[y,z]$ lies in the zero set of $f$. The two sequences name a $\mathrm B_I$ instance, and any answer is already a zero. The construction does not require the bracket lengths to tend to zero.

## Depends on

- [Zero finding in the intermediate value theorem](intermediate-value-problem.md)
- [Interval boundedness from one-sided names](interval-boundedness.md)
- [Weihrauch reducibility](weihrauch-reducibility-of-problems.md)

## Proof depends on

None.

## Sources

- V. Brattka and G. Gherardi, [*Effective choice and boundedness principles in computable analysis*](https://doi.org/10.2178/bsl/1294186663), *Bulletin of Symbolic Logic* 17 (2011), 73–117. [arXiv:0905.4685v4](https://arxiv.org/abs/0905.4685v4): Theorem 6.2, first reduction in the proof (p. 29).
