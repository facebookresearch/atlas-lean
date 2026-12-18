# The syntactic translation of normalized conjunctions into $\forall^{\pi}_{0}$

For a normalized $\forall^{\pi}_{0,2}$-conjunction $\psi$, choose a set variable $x_f$ for each map variable $f$ occurring in $\psi$. These choices are pairwise distinct and none occurs in $\psi$, either free or bound. For this choice, the $\forall^{\pi}_{0}$-formula $\tau(\psi)$ is obtained by making the following changes to the original syntax: replace each set-membership atom $x\in y$ by $x\in\bar\pi(y)$, replace each set quantifier $(\forall x\in y)$ by $(\forall x\in\bar\pi(y))$, and replace every occurrence of each map variable $f$ by $x_f$. Thus a map equality $f=g$ becomes $x_f=x_g$, and a pair quantifier $(\forall[x,y]\in f)$ becomes $(\forall[x,y]\in x_f)$. All other syntax is unchanged.

## Depends on

- [Normalized $\forall^{\pi}_{0,2}$-conjunctions](normalized-conjunction.md)
- [The two-sorted language $\forall^{\pi}_{0,2}$ of sets and maps with restricted quantifiers](language-forall-pi-0-2.md)
- [The one-sorted language $\forall^{\pi}_{0}$ of sets with ordered pairs](language-forall-pi-0.md)

## Proof depends on

None.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", GandALF 2012, EPTCS 96 (2012), doi:10.4204/EPTCS.96.17, arXiv:1210.2461v1, §4, definition and example of the translation, pp. 229–230.
