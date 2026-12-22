# Equivalence of quantifier-free interpretations between trees of bounded height is decidable

Whether two quantifier-free interpretations from edge-labelled trees of bounded height to unlabelled trees of bounded height produce isomorphic trees on every input is decidable.

The trees are rooted and unordered, and the height of a tree is the largest number of edges on a path from the root to a leaf. Fix integers $k, n \ge 0$ and a finite set $\Sigma$ of labels.

- **Inputs** are the trees of height at most $k$ whose edges carry labels in $\Sigma$, in the *edge representation*: the universe is the set of edges; for each label $a \in \Sigma$ a unary relation selects the edges labelled $a$; and a unary *parent function* maps each edge to its parent edge, and each edge leaving the root to itself. The tree with only a root is the empty structure.
- **Outputs** are the unlabelled trees of height at most $n$, represented by their set of nodes with the binary parent–child relation.

A *quantifier-free interpretation* from these inputs to these outputs is a [first-order interpretation with components](first-order-interpretation-with-components.md) all of whose formulas are quantifier-free; here the input vocabulary has the parent function besides relations and, unlike there, an input structure may be empty (the root-only tree).

**Theorem (Bojańczyk and Klin).** There is an algorithm that, given $k$, $n$, $\Sigma$ and two quantifier-free interpretations $f$ and $g$ from these inputs to these outputs, decides whether $f(t)$ and $g(t)$ are isomorphic trees for every input tree $t$.

## Remarks

The source's claims beyond the statement above. Quoted from Bojańczyk and Klin, arXiv:2311.04180v1, CC BY 4.0: Section 5, after Theorem 5.1: "We will even show that the problem is in polynomial time, assuming a suitable representation of quantifier-free interpretations, which we shall call patterns." Section 5.2, after Theorem 5.4: "Isomorphism of patterns can be decided in polynomial time using a straightforward dynamic programming algorithm. Note, however, that there is an exponential overhead in translating a quantifier-free interpretation $f_i$ to a pattern $\Phi_i$, hence the entire algorithm is not polynomial time."

## Depends on

- [First-order interpretation with components](first-order-interpretation-with-components.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk and B. Klin, "Polyregular functions on unordered trees of bounded height", *Proceedings of the ACM on Programming Languages* 8 (POPL), 2024, 1326–1351, [doi:10.1145/3632887](https://doi.org/10.1145/3632887); read in the authors' version [arXiv:2311.04180v1](https://arxiv.org/abs/2311.04180v1), whose numbering is cited here: Section 2, Example 1 (height of a tree); Section 5, the paragraphs before Theorem 5.1 (the output trees; the edge representation of input trees, whose paragraph makes the empty structure the root-only tree; quantifier-free interpretations with a function in the input vocabulary), Theorem 5.1 and the sentence after it; Sections 5.1–5.4 (the proof, through patterns, Lemma 5.3 and Theorem 5.4), with the remark after Theorem 5.4 on its running time.
