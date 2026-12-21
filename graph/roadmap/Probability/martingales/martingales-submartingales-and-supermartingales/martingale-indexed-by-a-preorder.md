# Martingales indexed by a preordered set

Let $\Omega$ carry a σ-algebra $\mathcal A$ and a measure $\mu$, let $\iota$ be a preordered set, let $(\mathcal F_i)_{i\in\iota}$ be a filtration, a family of sub-σ-algebras of $\mathcal A$ with $\mathcal F_i\subseteq\mathcal F_j$ whenever $i\le j$, and let $E$ be a real normed space. A family $(f_i)_{i\in\iota}$ of functions $f_i\colon\Omega\to E$ is a *martingale* with respect to $(\mathcal F_i)$ and $\mu$ if

1. each $f_i$ is strongly measurable for $\mathcal F_i$, and
2. $\mu[f_j\mid\mathcal F_i]=f_i$ $\mu$-almost everywhere whenever $i\le j$.

Here $\mu[g\mid\mathcal F_i]$ is the conditional expectation of $g$ given $\mathcal F_i$, with Mathlib's conventions: it is $0$ when $g$ is not $\mu$-integrable or when the restriction of $\mu$ to $\mathcal F_i$ is not σ-finite, and otherwise, when $E$ is not complete, it is $0$ (almost everywhere) unless $g$ is $\mathcal F_i$-strongly measurable, in which case it is $g$.
