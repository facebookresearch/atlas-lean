# Simon's factorization forest theorem

For a homomorphism from strings to a finite monoid, every nonempty string is the yield of a tree of bounded height that factorizes the string along the homomorphism.

Let $h \colon \Sigma^* \to M$ be a monoid homomorphism into a finite monoid $M$. An element $e \in M$ is *idempotent* if $e e = e$. A *factorization tree* for $h$ is a node-labeled tree, with the notions of height and yield of the [Simon structure of a tree](simon-structure-of-a-tree.md), such that:

- every leaf is labeled by a letter of $\Sigma$;
- every node that is not a leaf is labeled by the value of $h$ on the yield of the subtree of the node;
- for every node with at least three children there is an idempotent $e \in M$ such that the node and all of its children are labeled $e$.

**Theorem (Simon).** For every monoid homomorphism $h \colon \Sigma^* \to M$ into a finite monoid there is $k \in \{0, 1, \dots\}$ such that every nonempty string $w \in \Sigma^*$ is the yield of some factorization tree for $h$ of height at most $k$.

The statement concerns nonempty strings because a tree has at least one leaf and the yield of a leaf is a letter.

## Depends on

- [Simon structure of a tree](simon-structure-of-a-tree.md)

## Proof depends on

None.

## Sources

- I. Simon, "Factorization forests of finite height", *Theoretical Computer Science* 72(1), 1990, 65–94, the origin of the theorem, as cited by the source below.
- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Appendix A, the definition of a factorization tree and the sentence beginning "By the Factorization Forest Theorem" (the formulation used here, with strings and homomorphisms into finite monoids).
