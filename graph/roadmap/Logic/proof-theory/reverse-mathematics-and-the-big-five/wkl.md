# Weak König’s lemma: WKL₀

The axiom set of $\mathsf{WKL}_0$ consists of the axioms of $\mathsf{RCA}_0$ and the
single sentence **weak König’s lemma**. It says that for every infinite tree
$T\subseteq 2^{<\mathbb N}$ there is a coded path through $T$.

Here the nodes are finite strings of zeros and ones, the tree is closed under prefixes
and has strings of arbitrarily large length. The path is a function on all the numbers
with values in $\{0,1\}$, each of whose finite prefixes is in $T$. The hypothesis
restricts the labels themselves, not just the number of successors at a node.

## Depends on

- [Recursive comprehension: RCA₀](rca.md)
- [Trees on the natural numbers and their paths](trees.md)

## Proof depends on

None.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, Definitions I.6.5 and
  I.10.1 and §I.13, p. 48 (restriction on labels).
