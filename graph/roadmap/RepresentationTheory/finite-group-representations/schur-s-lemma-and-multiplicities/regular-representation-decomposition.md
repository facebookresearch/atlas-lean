# Decomposition of the regular representation of a finite group

Let $G$ be a finite group and $k$ an algebraically closed field whose characteristic does not
divide $|G|$. Let $V_1, \dots, V_r$ be the irreducible representations of $G$ over $k$, one from
each isomorphism class (by the source's Theorem 2.12 there are finitely many, and each is
finite-dimensional). Then the regular representation of $G$, the group algebra $k[G]$ on which
$G$ acts by left multiplication, is isomorphic to

$$\bigoplus_{i=1}^{r} \dim(V_i)\, V_i,$$

the direct sum in which each $V_i$ occurs $\dim V_i$ times.

## Depends on

- [Simple module over a ring](../../../Algebra/modules/simple-module.md), for irreducible representations of $G$, which are the simple $k[G]$-modules

## Proof depends on

- [Wedderburn isomorphism of a group algebra](group-algebra-wedderburn-isomorphism.md), with the source's example after Definition 2.1 ($\operatorname{End} V \cong (\dim V)\, V$ under left multiplication)

## Remarks

See also [Character of the regular representation](../fourier-transform-on-finite-groups/sum-finrank-mul-character.md),
the complex case at the level of characters.

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, <https://arxiv.org/abs/0901.0827v5>: Theorem 3.1 (ii) (Maschke), p. 33, under the standing assumption of §1.2 (p. 7) that $k$ is algebraically closed; Theorem 2.12, p. 26; the regular representation, Example 1.10 (2), p. 8. Published as Student Mathematical Library 59, American Mathematical Society, 2011; numbering and pages here are those of the arXiv version. (not read; unverified)
