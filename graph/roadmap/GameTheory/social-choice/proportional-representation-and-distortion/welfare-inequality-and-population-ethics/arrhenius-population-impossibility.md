# Arrhenius population axiology impossibility

No transitive ranking of populations can satisfy both the dominance addition condition and non-anti-egalitarianism while avoiding the Repugnant Conclusion that a huge population of lives barely worth living beats a flourishing one.

**Setting.** A population is a finite nonempty multiset of welfare levels in $\mathbb{R}$, with $0$ the level of a neutral life; write $A(n,h)$ for $n$ people all at level $h$. A welfarist axiology is a transitive relation $\succeq$ on populations with strict part $\succ$. Conditions:

- Dominance addition: if $P'$ arises from $P$ by raising the welfare of every original person and adding any number of people with positive welfare, then $P'\succeq P$. This is weak preference, which says more than that $P'$ is not worse, since $\succeq$ need not be complete.
- Non-anti-egalitarianism: if $Q$ is perfectly equal, has as many people as $P$, and has strictly larger total welfare than $P$, then $Q\succ P$.
- Avoiding the Repugnant Conclusion: there are $n\ge 1$, $h>0$ and $\ell\in(0,h)$ such that no population $A(N,b)$ with $N\ge 1$ and $0<b<\ell$ satisfies $A(N,b)\succ A(n,h)$.

**Theorem (Arrhenius 2000, impossibility form).** No welfarist axiology satisfies dominance addition and non-anti-egalitarianism and avoids the Repugnant Conclusion.

**Proof.** Fix $n,h,\ell$ and pick $0<\varepsilon<\ell$ and $\delta>0$. Let $A^+$ consist of $n$ people at $h+\delta$ and $M$ people at $\varepsilon$, so $A^+\succeq A(n,h)$ by dominance addition. Choose $M$ so large that

$$
\frac{n(h+\delta)+M\varepsilon}{n+M}<\ell,
$$

and pick $b$ strictly between this average and $\ell$. Then $A(n+M,b)$ has the same size as $A^+$ and larger total welfare, so $A(n+M,b)\succ A^+$, and transitivity gives $A(n+M,b)\succ A(n,h)$ with $0<b<\ell$.

**Conventions.** Arrhenius proves stronger versions in which these conditions are weakened and the conclusion is that one of several counterintuitive conclusions, including the Sadistic Conclusion, must hold.

## Depends on

None.

## Proof depends on

None.

## Sources

- Arrhenius, G. (2000). [An Impossibility Theorem for Welfarist Axiologies](https://doi.org/10.1017/s0266267100000249). Economics and Philosophy 16, 247-266.
