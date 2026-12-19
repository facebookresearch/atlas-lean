# Explicit binary codes on the Gilbert–Varshamov bound

Is there, for every fixed $\delta\in(0,\tfrac12)$, a deterministic polynomial-time construction of binary codes of length $n$ with relative distance at least $\delta$ and rate at least $1-H_2(\delta)-o(1)$? Random linear codes have these parameters with high probability, but no explicit family in the cited sources attains them.

Let $H_2(x)=-x\log_2x-(1-x)\log_2(1-x)$ for $x\in(0,1)$. Fix $\delta\in(0,\tfrac12)$. The question asks whether there exist a deterministic algorithm $\mathcal{A}$, a constant $c$ and a function $\eta:\mathbb{N}\to[0,\infty)$ with $\eta(n)\to0$ such that, for every sufficiently large $n$, on input $1^n$ the algorithm halts within $n^{c}$ steps and outputs a matrix $G\in\mathbb{F}_2^{k\times n}$ with

$$
k\ge\bigl(1-H_2(\delta)-\eta(n)\bigr)\,n
$$

such that every nonzero $x\in\mathbb{F}_2^k$ gives a codeword $xG$ of Hamming weight at least $\delta n$. The algorithm and $c$ may depend on $\delta$. The variant for arbitrary codes asks instead for an injective encoding $E:\{0,1\}^k\to\{0,1\}^n$ computable in time $n^{O(1)}$ whose image has minimum distance at least $\delta n$, with the same bound on $k$.

The endpoints are excluded for a reason: at $\delta=0$ the whole space works, and for $\delta\ge\tfrac12$ binary code families of relative distance $\delta$ have rate tending to $0$ by the Plotkin bound. Near $\delta=\tfrac12-\varepsilon$ the target rate $1-H_2(\delta)$ is $\Theta(\varepsilon^2)$.

## What would settle it

An explicit construction meeting the bound for every $\delta\in(0,\tfrac12)$ settles the question positively; one for a single $\delta$ settles that case. A proof that, for some $\delta$, every polynomial-time construction has rate at most $1-H_2(\delta)-\Omega(1)$ settles it negatively.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status.

Concatenated codes in the style of Forney and Justesen attain the Zyablov bound, which lies below the Gilbert–Varshamov bound for every $\delta\in(0,\tfrac12)$. Ta-Shma constructs explicit $\varepsilon$-balanced codes, in which every nonzero codeword has relative weight in $[\tfrac12-\varepsilon,\tfrac12+\varepsilon]$, with rate $\varepsilon^{2+o(1)}$, close to the Gilbert–Varshamov rate in the regime $\delta\to\tfrac12$. Whether the Gilbert–Varshamov rate is optimal at all for binary codes is a separate open problem; the McEliece–Rodemich–Rumsey–Welch bound is the best upper bound in the cited sources.

## Depends on

- [Gilbert–Varshamov bound, rate form](../../bounds-on-code-size/exists-code-exp-le-card.md)

## Proof depends on

None.

## Background

- [Random linear codes have distance near the Gilbert-Varshamov bound with high probability](../distance-of-random-linear-codes.md)
- [Gilbert–Varshamov bound for linear codes](../../bounds-on-code-size/exists-linear-code-finrank-eq.md)

## Sources

- Edgar N. Gilbert, "A Comparison of Signalling Alphabets", *Bell System Technical Journal* 31(3) (1952), https://doi.org/10.1002/j.1538-7305.1952.tb01393.x.
- Amnon Ta-Shma, "Explicit, Almost Optimal, Epsilon-Balanced Codes", *STOC 2017*, https://doi.org/10.1145/3055399.3055408 (poses explicit binary codes near the Gilbert–Varshamov bound as open).
- F. Jessie MacWilliams and Neil J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland, 1977 (Chapter 17 on asymptotic bounds).
