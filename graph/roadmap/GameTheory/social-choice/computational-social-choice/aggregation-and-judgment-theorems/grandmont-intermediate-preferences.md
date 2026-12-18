# Grandmont's intermediate preferences theorem

When voters are ordered by a type and each voter's preferences lie between those of voters with more extreme types, majority voting simply reproduces the preferences of the median type, so it is transitive.

**Setting.** Let $X$ be a set of alternatives and let $n$ be odd. Voter $i\in\{1,\dots,n\}$ has a type $t_i\in\mathbb R$ with $t_1\le t_2\le\dots\le t_n$ and a linear order $\succ_i$ on $X$, where voters of equal type have equal preferences. The family is *intermediate* if for all $a,b,c$ with $t_a\le t_b\le t_c$ and all $x,y\in X$,

$$
x\succ_a y\ \text{and}\ x\succ_c y\ \Longrightarrow\ x\succ_b y .
$$

Let $m=(n+1)/2$ be the median index. Majority ranks $x$ above $y$ iff more than $n/2$ voters prefer $x$ to $y$.

**Theorem (Grandmont 1978).** Under intermediate preferences, for all $x\ne y$ majority ranks $x$ above $y$ if and only if $x\succ_m y$. Hence the majority relation equals $\succ_m$ and is a linear order.

*Proof idea.* For each pair, intermediateness makes both $\{i : x\succ_i y\}$ and $\{i : y\succ_i x\}$ intervals of indices; they partition $\{1,\dots,n\}$, so the one containing $m$ has more than $n/2$ members.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Grandmont (1978), Intermediate preferences and the majority rule, Econometrica 46, 317-330](https://doi.org/10.2307/1913903)
