# Saporiti's strategy-proofness on single-crossing domains

When preferences can be ordered so that any two alternatives switch rank at most once along the order, the unanimous, anonymous and strategy-proof voting rules on a maximal such domain are median rules: they select the median of the voters' top choices and of fixed phantom values.

**Setting.** Let $X$ be finite with a linear order $<$ and let $D=\{\succ^1,\dots,\succ^m\}$ be a set of linear orders on $X$, listed so that $D$ is *single-crossing*: for all $x<y$ and $j<k$, $y\succ^j x$ implies $y\succ^k x$. Assume every $x\in X$ is the top of some order in $D$, so tops are nondecreasing in the index. For $N=\{1,\dots,n\}$ let $f:D^N\to X$, with $\tau_i$ the top of voter $i$.

**Theorem (Saporiti 2009).** On a maximal single-crossing domain, $f$ is unanimous, anonymous and strategy-proof if and only if it is a peak rule: it selects the median of the $n$ reported peaks and $n-1$ fixed phantom peaks, each of which is the top of some admissible preference order. In min-max form,

$$
f(\succ_1,\dots,\succ_n)=\min_{S\subseteq N}\max\bigl(\{\alpha_S\}\cup\{\tau_i : i\in S\}\bigr),
$$

with minima and maxima taken for $<$ and with $\alpha_S$ depending only on $|S|$, by anonymity. This is an anonymous generalized median voter scheme on the tops (see [Generalized median voter scheme](generalized-median-voter-scheme.md)).

## Expansion

- On any single-crossing domain as in the setting, with every alternative a possible top, show that an onto strategy-proof rule is unanimous and depends only on the voters' tops. If $x$ is attained at some profile, moving the voters one at a time to orders with top $x$ keeps the outcome $x$; this gives unanimity.
- For the dependence on tops, note first that all orders in $D$ are single-peaked for $<$: a voter with top $a<b$ comes before a voter with top $b$ in the list and so prefers $b$ to every $c>b$, and symmetrically on the other side. By strategy-proofness the outcome does not decrease when the index of one voter's order increases. Suppose that two orders $R$ and $R'$ of one voter with the same top $p$ give different outcomes $x<y$ at some reports of the others. Then this voter prefers $x$ under $R$ and $y$ under $R'$, so $x<p<y$. Let another voter with top below $p$ switch to $R$. If the first voter reports $R'$, the outcome stays $y$: it cannot fall, and the switching voter prefers $y$ to everything above it. If the first voter reports $R$, the new outcome $x'$ satisfies $x\le x'\le y$ and is still below $p$: it is not $y$, because the switching voter prefers $x$ to $y$ under $R$, and it is not in $[p,y)$, because the first voter would then report $R$ instead of $R'$. In the same way every voter with top above $p$ can switch to $R'$. In the end all tops are $p$ and the two outcomes still lie strictly on different sides of $p$, which contradicts unanimity.
- Show the rule is monotone in tops with respect to the order on alternatives induced by the single-crossing ordering.
- From here on let the domain be maximal and the rule anonymous. Derive the min-max representation by using strategy-proofness to show that each threshold decision, whether the outcome is at most $x$, depends only on the coalition of voters whose peaks are at most $x$; unanimity and anonymity then give coefficients that depend only on the size of the coalition. Monotonicity and unanimity alone are not enough: on $\{0,1,2\}$ the mean of two peaks, rounded down, is monotone, unanimous and anonymous, but its value $1$ at $(0,2)$ would need the phantom $1$, and with this phantom the value at $(0,1)$ would be $1$ instead of $0$. Maximality is needed too: on the domain of the orders $0\succ1\succ2$, $1\succ0\succ2$ and $2\succ1\succ0$ let the outcomes for the second top $0,1,2$ be $0,0,2$ if the first top is $0$, $0,1,2$ if it is $1$, and $2,2,2$ if it is $2$. This rule is unanimous, anonymous and strategy-proof, but when the second top is $0$, moving the first top from $1$ to $2$ changes the outcome from $0$ to $2$ although the same voters have tops at most $0$. Verify that the median rules with phantom values are strategy-proof.

## Depends on

- [Generalized median voter scheme](generalized-median-voter-scheme.md)

## Proof depends on

- [Generalized median voter scheme](generalized-median-voter-scheme.md)

## Sources

- [Saporiti (2009), Strategy-proofness and single-crossing, Theoretical Economics 4, 127-163](https://econtheory.org/ojs/index.php/te/article/viewFile/20090127/2516/128)
