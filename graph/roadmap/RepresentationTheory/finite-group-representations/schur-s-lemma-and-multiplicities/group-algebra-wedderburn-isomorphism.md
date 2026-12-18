# Wedderburn isomorphism of a group algebra

Let $G$ be a finite group and $k$ an algebraically closed field whose characteristic does not
divide $|G|$. Let $k[G]$ be the group algebra: the $k$-vector space with basis
$\{a_g : g \in G\}$ and multiplication $a_g a_h = a_{gh}$. Let $V_1, \dots, V_r$ be the irreducible
representations of $G$ over $k$, one from each isomorphism class (by the source's Theorem 2.12
there are finitely many, and each is finite-dimensional), with $\rho_i \colon G \to GL(V_i)$ the
action on $V_i$. Then the linear map

$$\psi \colon k[G] \to \bigoplus_{i=1}^{r} \operatorname{End} V_i, \qquad a_g \mapsto \bigl(\rho_1(g), \dots, \rho_r(g)\bigr),$$

is an isomorphism of algebras. It is also an isomorphism of representations of $G$, where $G$ acts
on $k[G]$ by $h \cdot x = a_h x$ and on $\bigoplus_i \operatorname{End} V_i$ by
$h \cdot (x_i)_i = (\rho_i(h) x_i)_i$.

## Depends on

- [Simple module over a ring](../../../Algebra/modules/simple-module.md), for irreducible representations of $G$, which are the simple $k[G]$-modules

## Proof depends on

- [Maschke's theorem: the group algebra is semisimple](../../representations-of-groups/semisimple-representations/maschke-group-algebra-semisimple.md), with the source's Proposition 2.16

## Remarks

See also [Sum of squares of the Wedderburn block sizes](../characters-of-representations/wedderburn-sum-sq-eq-card.md),
which gives an isomorphism of $k[G]$ with a product of matrix algebras without naming its blocks,
and the pages on the [Wedderburn decomposition of the group algebra](../wedderburn-decomposition-of-the-group-algebra/README.md).

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, <https://arxiv.org/abs/0901.0827v5>: Theorem 3.1 (ii) (Maschke), p. 33, under the standing assumption of §1.2 (p. 7) that $k$ is algebraically closed; Theorem 2.12, p. 26; the group algebra, Example 1.6 (5), p. 7. Published as Student Mathematical Library 59, American Mathematical Society, 2011; numbering and pages here are those of the arXiv version. (not read; unverified)
