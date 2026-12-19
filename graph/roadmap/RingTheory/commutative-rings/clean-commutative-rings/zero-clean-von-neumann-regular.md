# Cleanness relative to the zero ideal characterizes von Neumann regularity

**Theorem (Iberkleid and McGovern, Theorem 2.2(1)–(3)).** Let $R$ be a commutative ring with identity and write $0$ for its zero ideal. The following are equivalent:

1. $R$ is $0$-clean.
2. $R$ is weakly $0$-clean.
3. $R$ is von Neumann regular: for each $a\in R$ there is an $x\in R$ with $a=a^2x$.

## Depends on

- [Clean decompositions relative to an ideal](relative.md)
- [Weakly clean decompositions relative to an ideal](weakly-ideal-clean.md)

## Proof depends on

- [An element of a commutative ring is a unit if and only if it lies in no maximal ideal](../prime-ideals-and-radicals/unit-iff-in-no-maximal-ideal.md)

## Proof

A $0$-clean decomposition supplies the difference allowed in a weakly $0$-clean decomposition. Conversely, to obtain von Neumann regularity from weak $0$-cleanness, fix $a\in R$ and choose an idempotent $e$ with $ae=0$ such that one of $a-e$ and $a+e$ is a unit $u$. Either choice gives $au=a^2$, so $a=a^2u^{-1}$.

Now assume von Neumann regularity, and for $a\in R$ choose $x\in R$ with $a=a^2x$. The element $xa$ is idempotent, so $e=1-xa$ is idempotent, and $ae=0$. For every maximal ideal $M$ of $R$, $a\in M$ if and only if $e\notin M$. Thus exactly one of $a$ and $e$ lies in $M$, so $a-e$ lies in no maximal ideal and is a unit. This gives a $0$-clean decomposition.

## Sources

- Wolf Iberkleid and Warren Wm. McGovern, [*Classes of Commutative Clean Rings*](https://www.numdam.org/item/AFST_2010_6_19_S1_101_0.pdf), Annales de la Faculté des Sciences de Toulouse, série 6, 19, special issue (2010), §2, Theorem 2.2(1)–(3), p. 106. The reverse direction uses the construction in the proof of (5) implies (1), starting from $a=a^2x$.
