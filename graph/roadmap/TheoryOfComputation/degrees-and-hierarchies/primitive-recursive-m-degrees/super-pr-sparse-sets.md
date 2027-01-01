# Super pr-sparse sets

Let $A\subseteq\mathbb N$ be a computable set and $f:\mathbb N\to\mathbb N$ a strictly increasing computable function. $A$ is *super pr-sparse via $f$* if

1. $A$ is not primitive recursive;
2. the graph of $f$ is a primitive recursive set;
3. $A\subseteq\operatorname{range}(f)$, and some fixed program computing the characteristic function $\chi_A$ of $A$, with steps counted in a fixed standard machine model, halts on input $f(x)$ within $f(x+1)$ steps, for every $x$;
4. for every primitive recursive function $p$ there is $n_p$ with $f(n+1)>p(f(n))$ for all $n\ge n_p$.

A set is *super pr-sparse* if it is super pr-sparse via some such $f$.

## Remarks

The source's claims beyond the statement above. Kalmurzayev, Bazhenov and Iskakov adapt the super sparse sets of Ambos-Spies, used by Downey and Nies, to primitive recursive reductions (Section 3).

## Depends on

None.

## Proof depends on

None.

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, "Undecidability of the degree structure of primitive recursive $m$-reducibility", *Journal of Logic and Computation* 35(4), article exae074, 2025, doi:10.1093/logcom/exae074; read in arXiv:2311.15253v1, titled "A note on the degree structure of primitive recursive m-reducibility", <https://arxiv.org/abs/2311.15253v1>: Section 3, Definition 3.1.
