# The two cases for the Burnside test group

Fix an odd composite integer $n\ge 665^2$ at least as large as the threshold of the periodic quotient theorem for $p=10$. Write $\mathfrak B_n$ for the class of groups satisfying $x^n=1$. Fix finite presentations of $H,G_+,G_-$ relative to $\mathfrak B_n$, where $H$ has unsolvable word problem. Let $\mathcal P$ be a property of groups in $\mathfrak B_n$ that holds for $G_+$ but for no group in $\mathfrak B_n$ containing a copy of $G_-$.

Use the test group $L_n(w)$ for words $w$ in the generators of $H$ and their inverses. Fix the blocks and lists of lengths in that construction independently of $w$. Assume that whenever $w$ is nontrivial in $H$, the defining relations of $L(w)$ over the free product satisfy the power-free $C'_\ast(1/6,10)$ condition.

Then a finite presentation of $L_n(w)$ relative to $\mathfrak B_n$ is computable from $w$, and $L_n(w)$ has $\mathcal P$ if and only if $w$ represents the identity in $H$. More precisely:

- If $w$ represents the identity in $H$, then $L_n(w)\cong G_+$.
- If $w$ does not represent the identity in $H$, then $G_-$ embeds in $L_n(w)$.

## Depends on

- [The test group of a word in a Burnside variety](burnside-test-group.md)
- [Groups finitely presented in a Burnside variety](../higman-embedding-in-burnside-varieties/burnside-presented.md)
- [Solvable word problem](../../presentations-and-decision-problems/word-problem-for-groups/word-problem-solvable.md)
- [Power-free small cancellation with a bound on repeated blocks](bounded-power-small-cancellation.md)
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Group homomorphism](../../semigroups-and-monoids/group-homomorphism.md)

## Proof depends on

- [Periodic quotient theorem for small cancellation over free products](periodic-quotient-theorem.md)

## Expansion

Separate the computation of the relative presentation, the isomorphism in the identity case and the embedding in the nonidentity case. The existence of a uniform choice of lengths is not part of this conditional statement.

## Sources

- R. Coulon and D. Gruber, *Small cancellation theory over Burnside groups*, Advances in Mathematics 353 (2019), 722–775, [arXiv:1705.09651v3](https://arxiv.org/abs/1705.09651v3), §2.3, proof of Theorem 2.9, p. 10 (choice of threshold) and p. 11 (the two cases following (1) and the paragraph on computing the presentation).
