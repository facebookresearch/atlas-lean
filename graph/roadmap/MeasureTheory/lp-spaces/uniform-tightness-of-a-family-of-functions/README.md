# Uniform tightness of a family of functions

Let $\mu$ be a measure on a measurable space $X$, let $(f_i)_{i\in I}$ be functions from $X$ to a normed additive commutative group, and let $p\in[0,\infty]$. The family is uniformly tight in the extended $L^p$ seminorm if, for each $\varepsilon\in(0,\infty]$, some set $S\subseteq X$ of finite $\mu$-mass makes every tail seminorm at most $\varepsilon$. The tail function equals $f_i$ outside $S$ and zero on $S$. The definition does not require $S$ to be measurable; for such $S$, finite $\mu$-mass means that the canonical outer measure $\mu(S)$ is finite. The seminorm first tests whether the tail function is $\mu$-almost everywhere strongly measurable. If not, its value is $\infty$ for every $p$, including $0$ and $\infty$. If the test passes, the value at $p=0$ is zero and at $p=\infty$ it is the essential supremum of the tail norm. For an empty family one may take $S=\varnothing$. At tolerance $\varepsilon=\infty$ the empty cutoff $S=\varnothing$ works for any family, since even an infinite tail seminorm satisfies the non-strict bound.

## Idea

A different cutoff for each function would not give uniform control. For example, narrow bumps can have equal norms while travelling farther apart; controlling the whole family asks for one finite-mass set for a given tolerance, not a bound on each norm separately.

## Statements

- [One finite-mass set controls all the tails](one-finite-mass-set-controls-all-the-tails.md)
