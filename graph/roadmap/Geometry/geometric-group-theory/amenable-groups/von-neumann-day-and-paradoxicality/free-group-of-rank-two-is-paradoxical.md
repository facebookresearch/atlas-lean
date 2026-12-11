# The free group of rank two is paradoxical

The free group $F_2 = \langle a, b \rangle$ is paradoxical, via a decomposition into four pieces by the first letter of reduced words.

**Theorem.** The free group $F_2 = \langle a, b \rangle$ is paradoxical. Explicitly, write $W(x)$ for the set of reduced words beginning with the letter $x \in \{a, a^{-1}, b, b^{-1}\}$. Then

$$
F_2 = W(a) \cup a\, W(a^{-1}) = W(b) \cup b\, W(b^{-1}),
$$

where $W(a), W(a^{-1}), W(b), W(b^{-1})$ are pairwise disjoint.

**Proof idea.** Every reduced word not beginning with $a$ is $a$ times a reduced word beginning with $a^{-1}$, and similarly for $b$.

## Depends on

- [Paradoxical decomposition of a group action](paradoxical-decomposition-of-a-group-action.md)
- [Free group](../../../../GroupTheory/free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../../../GroupTheory/free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)

## Proof depends on

- [Reduced-word normal form of an element of a free group](../../../../GroupTheory/free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)

## Sources

- Stan Wagon, *The Banach–Tarski Paradox*, Cambridge University Press, 1993, [DOI 10.1017/CBO9780511609596](https://doi.org/10.1017/CBO9780511609596), Chapter 1, Theorem 1.2.
