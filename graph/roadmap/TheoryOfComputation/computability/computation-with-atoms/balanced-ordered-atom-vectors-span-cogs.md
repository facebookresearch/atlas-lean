# Balanced ordered-atom vectors are spanned by cogs

Let $K$ be any field with trivial atom action and $k\ge 1$ an integer. View
$\operatorname{Lin}_K(T_k)$ as the functions of finite support on the
strictly increasing rational $k$-tuples $T_k$. Identify a tuple with its set
of entries, written in increasing order. Given $v\in\operatorname{Lin}_K(T_k)$,
call $v$ balanced if for every $(k-1)$-element set $S$ of rational atoms and
for each open interval $J$ cut out by $S$ (including its unbounded intervals),

$$
\sum_{a\in J} v(S\cup\{a\})=0.
$$

The sum includes only finitely many nonzero coefficients. If $k=1$, then
$S=\varnothing$ and the only interval is $\mathbb Q$ itself.

The balanced vectors are exactly the linear span of all *cogs*: for each
$a_1<b_1<\cdots<a_k<b_k$, take the alternating sum of the basis tuples that
choose $a_i$ or $b_i$ at each position, with coefficient $(-1)^j$ for a tuple
choosing $j$ of the $b_i$.

## Depends on

- [Orbit-finitely spanned vector spaces](orbit-finitely-spanned-vector-spaces.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, J. Fijalkow, B. Klin and J. Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), §4.1, Eqs. (3)–(5) and Claim 4.7.
