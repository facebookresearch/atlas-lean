# The infinite Post correspondence problem is undecidable for instances of size $n + 6$

Undecidability of termination for a semi-Thue system with $n$ rules transfers to the infinite Post correspondence
problem for instances whose domain alphabet has $n + 6$ letters.

**Lemma (Halava and Harju).** If the termination problem is undecidable for a semi-Thue system $T$ with $n$ rules,
then the [infinite Post correspondence problem](the-infinite-post-correspondence-problem.md) is undecidable for
instances of size $n + 6$.

The size of an instance $(h, g)$ with $h, g : A^* \to B^*$ is the number of letters of its domain alphabet $A$. The
instances that establish the lemma are the
[instances built from $T$ and an input word](the-size-n-plus-six-instance-of-a-semi-thue-syst.md), whose target
alphabet $B = \{a, b, d, \#\}$ has four letters; the input word of the termination problem becomes the parameter
$u$ of the instance.

## Depends on

- [The infinite Post correspondence problem](the-infinite-post-correspondence-problem.md)
- [Termination of a semi-Thue system on a word](../string-rewriting-systems/termination-of-a-semi-thue-system.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The size-$(n+6)$ instance built from a semi-Thue system](the-size-n-plus-six-instance-of-a-semi-thue-syst.md)
- [Infinite solutions of the size-$(n+6)$ instance and infinite derivations](infinite-solutions-of-the-size-n-plus-six-instan.md)

## Sources

- V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO – Theoretical Informatics and Applications* 40(4):551–557, 2006, doi:10.1051/ita:2006039: Lemma 2 and its proof, and Section 1 (the size of an instance). Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2006039.pdf (the published version).
