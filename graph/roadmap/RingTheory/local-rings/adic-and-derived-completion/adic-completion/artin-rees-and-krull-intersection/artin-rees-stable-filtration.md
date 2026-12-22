# Artin–Rees for a stable filtration

Let $A$ be a commutative Noetherian ring with identity, $I$ an ideal of $A$, and $M$ a finitely generated $A$-module. An $I$-filtration $(F_n)_{n\geq0}$ consists of submodules of $M$ with $IF_n\subseteq F_{n+1}\subseteq F_n$ for every $n$; its zeroth term need not be $M$. It is stable if $IF_n=F_{n+1}$ for all sufficiently large $n$.

If $F$ is stable and $G$ is any $I$-filtration of $M$, then their termwise intersection is stable: there is an integer $c\geq0$ such that

$$
I(F_n\cap G_n)=F_{n+1}\cap G_{n+1}\qquad(n\geq c).
$$

## Remarks

Altman–Kleiman consider a fixed submodule $N$ of a finitely generated module $M$ over a Noetherian ring. A stable $\mathfrak q$-filtration on $M$ induces a stable $\mathfrak q$-filtration on $N$ with stages $N\cap F^n M$. The credited declaration allows the second filtration to vary with $n$ and does not require either filtration to begin at $M$.

## Sources

- Altman–Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf) (2013), Lemma 20.18, p. 121, for the induced filtration on a fixed submodule.
- Formal statement: [Ideal.Filtration.Stable.inter_right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Filtration.lean#L374 "Ideal.Filtration.Stable.inter_right").
