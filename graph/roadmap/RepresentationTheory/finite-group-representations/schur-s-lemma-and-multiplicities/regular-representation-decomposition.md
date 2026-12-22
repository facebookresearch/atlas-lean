# Decomposition of the regular representation of a finite group

Let $G$ be a finite group and $k$ an algebraically closed field whose characteristic does not
divide $|G|$. Let $V_1, \dots, V_r$ be the irreducible representations of $G$ over $k$, one from
each isomorphism class (there are finitely many, and each is
finite-dimensional; see Webb, §1.2, p. 7). Then the regular representation of $G$, the group algebra $k[G]$ on which
$G$ acts by left multiplication, is isomorphic to

$$\bigoplus_{i=1}^{r} \dim(V_i)\, V_i,$$

the direct sum in which each $V_i$ occurs $\dim V_i$ times.

## Depends on

- [Simple module over a ring](../../../Algebra/modules/simple-module.md), for irreducible representations of $G$, which are the simple $k[G]$-modules

## Proof depends on

- [Wedderburn isomorphism of a group algebra](group-algebra-wedderburn-isomorphism.md), with the proof of Webb’s Corollary 2.1.4 ($\operatorname{End} V \cong (\dim V)\, V$ under left multiplication)

## Remarks

See also [Character of the regular representation](../fourier-transform-on-finite-groups/sum-finrank-mul-character.md),
the complex case at the level of characters.

## Sources

- P. Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), version of 23 February 2016, §1.1, pp. 4–5 (regular action); §1.2, p. 7 (finiteness); §2.1, Corollary 2.1.4 and its proof, pp. 16–17 (matrix blocks as left modules), and Corollary 2.1.5(2), p. 17 (multiplicities).
- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, §1.2, p. 7; Example 1.10(2), p. 8; example after Definition 2.1, p. 23; Theorem 2.12, p. 26; Theorem 3.1(ii), p. 33. (not read; unverified)
