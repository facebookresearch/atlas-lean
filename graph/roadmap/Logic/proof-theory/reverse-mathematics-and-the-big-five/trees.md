# Trees on the natural numbers and their paths

Write $\mathbb N^{<\mathbb N}$ for the codes of finite strings of numbers in
$\mathsf{RCA}_0$. A tree $T$ is a subset of these codes closed under taking prefixes.
The empty tree is allowed. A path is a coded function $f:\mathbb N\to\mathbb N$
such that the string $(f(0),\ldots,f(k-1))$ belongs to $T$ for every $k$, including
$k=0$. The quantifier over paths is a set quantifier of the theory.

Write $2^{<\mathbb N}$ for the tree of strings with entries in $\{0,1\}$. In contrast,
a *finitely branching* tree allows arbitrary numerical entries: for each $s\in T$ there
are only finitely many $i$ with $s$ followed by $i$ in $T$; the bound may depend on $s$.

A subtree is a tree contained in $T$. Two strings are incompatible if neither is a prefix
of the other. A tree is *perfect* if every node has two incompatible extensions in the
tree. This condition also admits the empty tree.

## Depends on

- [Recursive comprehension: RCA₀](rca.md)
- [Pairs, functions and finite sequences](sequence-codes.md)

## Proof depends on

None.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, Definitions I.6.5–I.6.6,
  Example I.8.8, Theorems I.9.3(9) and I.9.4(1), and Definition I.10.1.
