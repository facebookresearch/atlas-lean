# The one-sorted language $\forall^{\pi}_{0}$ of sets with ordered pairs

A $\forall^{\pi}_{0}$-formula is a finite conjunction of clauses using only set variables. Each clause consists of a quantifier-free Boolean combination of atoms $x=y$, $x\in\bar\pi(z)$, and $[x,y]\in z$, preceded by a prefix of $n\ge 0$ restricted universal quantifiers. For some $0\le h\le n$, quantifier $i$ is $(\forall x_i\in\bar\pi(z_i))$ for $1\le i\le h$ and $(\forall[x_i,y_i]\in z_i)$ for $h<i\le n$. No domain variable $z_i$ is among the variables bound by the prefix. An empty prefix leaves the matrix unchanged, and an empty conjunction is true.

Use a pair-aware interpretation $I$ with pairing function $\pi^I$ on the von Neumann universe $V$. The term $\bar\pi(z)$ denotes the elements of $Iz$ that are not values of $\pi^I$, and $[x,y]$ denotes $\pi^I(Ix,Iy)$. Atoms are evaluated by set equality and membership, and Boolean connectives by their usual truth tables. The quantifier $(\forall x\in\bar\pi(z))$ requires its scope to hold for every reassignment of $x$ to an element of the set denoted by $\bar\pi(z)$. The quantifier $(\forall[x,y]\in z)$ requires its scope to hold for every reassignment of the variables in $\{x,y\}$ for which the resulting pair belongs to $Iz$; if the two symbols coincide, they receive the same value. In either case the pairing function and all other variable values are unchanged. A formula is satisfiable if some such interpretation makes it true.

## Depends on

- [The two-sorted language $\forall^{\pi}_{0,2}$ of sets and maps with restricted quantifiers](language-forall-pi-0-2.md)
- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)
- [Pairing functions on the von Neumann universe](pairing-function.md)

## Proof depends on

None.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", GandALF 2012, EPTCS 96 (2012), doi:10.4204/EPTCS.96.17, arXiv:1210.2461v1, §4, syntax and semantics of the one-sorted fragment, p. 229.
