# The Bieri–Neumann–Strebel invariant is open in the character sphere

Let $G$ be a group with a finite generating set $X$, put $X^{\pm}=X\cup X^{-1}$, and use the Cayley graph $\Gamma(G,X)$ and the [Bieri–Neumann–Strebel invariant](bns-invariant.md) $\Sigma^1(G,X)$. A *walk* is a finite sequence of vertices in which successive ones are equal or adjacent. A character of $G$ is determined by its values on $X$, so the characters form a real vector space of finite dimension, with the topology of the values on $X$. The character sphere $S(G)$, the set of the nonzero characters modulo multiplication by positive real numbers, has the quotient topology.

1. Let $\chi\colon G\to\mathbb R$ be a nonzero character and $t\in X^{\pm}$ with $\chi(t)>0$. Then $[\chi]\in\Sigma^1(G,X)$ if and only if for every $x\in X^{\pm}$ there is a walk in $\Gamma(G,X)$ from $t$ to $xt$ on which $\chi>\min(0,\chi(x))$.
2. The set of the nonzero characters $\chi$ with $[\chi]\in\Sigma^1(G,X)$ is open in the real vector space of all characters of $G$.
3. $\Sigma^1(G,X)$ is open in $S(G)$.

The condition in 1 involves only finitely many vertices, so it survives a small change of $\chi$.

## Depends on

- [Finitely generated group](../../finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Character sphere and the Bieri–Neumann–Strebel invariant](bns-invariant.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- R. Bieri, W. D. Neumann and R. Strebel, "A geometric invariant of discrete groups", *Inventiones Mathematicae* 90 (1987), 451–477 (not read; unverified): background, for the invariant.
- The statement in this form and its proof are derived here.
