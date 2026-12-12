# Leaf size of a conjunction on disjoint inputs

Fix $d\ge 2$. Let $f:\{0,1\}^n\to\{0,1\}$ and $g:\{0,1\}^m\to\{0,1\}$ be nonconstant Boolean functions. On the two disjoint blocks of variables, set $h(x,y)=f(x)\wedge g(y)$. For minimum leaf sizes at depth $d$, the choice of output gate matters:

$$
\begin{aligned}
L_d^{\wedge}(h)&=L_d^{\wedge}(f)+L_d^{\wedge}(g),\\
L_d^{\vee}(h)&\ge L_d^{\vee}(f)+L_d^{\vee}(g).
\end{aligned}
$$

## Depends on

- [Minimum leaf size with an AND or OR output gate](formula-leaf-size.md)

## Proof depends on

Restriction of a formula by fixing one block of input bits.

## Sources

- Rahul Ilango, [*Approaching MCSP from Above and Below*](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, Lemma 2.3, pp. 34:12–13 (nonconstant factors).
