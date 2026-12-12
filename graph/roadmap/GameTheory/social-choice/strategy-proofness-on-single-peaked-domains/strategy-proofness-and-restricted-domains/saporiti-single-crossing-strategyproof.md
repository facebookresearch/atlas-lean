# Saporiti's strategy-proofness on single-crossing domains

When preferences can be ordered so that any two alternatives switch rank at most once along the order, the strategy-proof voting rules that reach every alternative are augmented median voter rules: min-max rules on voters' top choices with fixed phantom values.

**Setting.** Let $X$ be finite with a linear order $<$ and let $D=\{\succ^1,\dots,\succ^m\}$ be a set of linear orders on $X$, listed so that $D$ is *single-crossing*: for all $x<y$ and $j<k$, $y\succ^j x$ implies $y\succ^k x$. Assume every $x\in X$ is the top of some order in $D$, so tops are nondecreasing in the index. For $N=\{1,\dots,n\}$ let $f:D^N\to X$, with $\tau_i$ the top of voter $i$.

**Theorem (Saporiti 2009).** On a maximal single-crossing domain, $f$ is unanimous, anonymous and strategy-proof if and only if it is a peak rule: it selects the median of the $n$ reported peaks and $n-1$ fixed phantom peaks, each of which is the top of some admissible preference order.

$$
f(\succ_1,\dots,\succ_n)=\min_{S\subseteq N}\max\bigl(\{\alpha_S\}\cup\{\tau_i : i\in S\}\bigr),
$$

with minima and maxima taken for $<$. This is a generalized median voter scheme on the tops (see [Generalized median voter scheme](generalized-median-voter-scheme.md)); the anonymous rules are medians with $n-1$ phantom values.

## Expansion

- Show strategy-proof onto rules on a single-crossing domain are unanimous and depend only on the voters' tops.
- Show the rule is monotone in tops with respect to the order on alternatives induced by the single-crossing ordering.
- Derive the min-max representation from monotonicity and ontoness, and verify that augmented median voter rules are strategy-proof.

## Depends on

- [Generalized median voter scheme](generalized-median-voter-scheme.md)

## Proof depends on

- [Generalized median voter scheme](generalized-median-voter-scheme.md)

## Sources

- [Saporiti (2009), Strategy-proofness and single-crossing, Theoretical Economics 4, 127-163](https://econtheory.org/ojs/index.php/te/article/viewFile/20090127/2516/128)
