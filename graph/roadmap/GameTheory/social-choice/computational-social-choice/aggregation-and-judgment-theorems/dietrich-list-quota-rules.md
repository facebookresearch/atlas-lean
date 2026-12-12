# Dietrich-List consistency of quota rules

A quota rule accepts a proposition when at least $k$ of $n$ individuals accept it. It always yields a consistent collective judgment exactly when $k$ exceeds $n-n/z$, where $z$ is the size of the largest minimally inconsistent set of propositions in the agenda.

**Setting.** Let the *agenda* $X$ be a finite nonempty set of contingent propositional formulas closed under negation (with $\neg\neg p$ identified with $p$). A set $Y\subseteq X$ is *minimally inconsistent* if $Y$ is inconsistent and every proper subset is consistent; let $z\ge 2$ be the largest size of a minimally inconsistent subset of $X$. Each of $n\ge 1$ individuals holds a *judgment set* $J_i\subseteq X$ that is consistent and complete (contains $p$ or $\neg p$ for every $p\in X$). For an integer threshold $1\le k\le n$ the *uniform quota rule* is

$$
F_k(J_1,\dots,J_n)=\{p\in X : |\{i : p\in J_i\}|\ge k\}.
$$

**Theorem (Dietrich-List 2007).** The collective set $F_k(J_1,\dots,J_n)$ is consistent for every profile of complete consistent judgment sets if and only if

$$
k\ >\ n-\frac{n}{z}.
$$

*Proof idea.* If $F_k$ contained a minimally inconsistent $Y$ of size $z'\le z$, the acceptances would total at least $z'k>n(z'-1)$, so some individual would accept all of $Y$. Conversely, if $k\le n-n/z$, split the individuals into $z$ groups of size at most $n-k$ and let group $j$ reject only the $j$-th member of a minimally inconsistent set of size $z$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Dietrich and List (2007), Judgment aggregation by quota rules, Journal of Theoretical Politics 19, 391-424](https://doi.org/10.1177/0951629807080775)
