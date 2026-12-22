# Complexifying the underlying real representation

Let $V$ be a finite-dimensional irreducible complex representation of a finite group $G$. Write $V_{\mathbb R}$ for the same representation with scalars restricted to $\mathbb R$, and $V^*$ for its complex dual with the contragredient action. Here $\mathbb C$ acts on the first factor and $G$ on the $V_{\mathbb R}$ factor. There is an isomorphism of complex $G$-representations

$$
\mathbb C\otimes_{\mathbb R}V_{\mathbb R}\ \cong\ V\oplus V^*.
$$

## Depends on

- [Isomorphism classes of simple representations](../../burnside-s-p-a-q-b-theorem/irr.md)
- [Base change of a representation](../../../../RepresentationTheory/representations-of-groups/absolutely-irreducible-representations/base-change.md)

## Proof depends on

- [Character of dual representation equals conjugate](../../../../RepresentationTheory/finite-group-representations/characters-of-representations/char-dual-eq-conj.md)
- [Characters determine finite-dimensional representations](../../../../RepresentationTheory/finite-group-representations/characters-of-representations/characters-determine-representations.md)

## Expansion

- Prove that the map $\mathbb{C} \otimes_{\mathbb{R}} \mathbb{C} \to \mathbb{C} \times \mathbb{C}$ given by $a \otimes b \mapsto (ab, a\bar{b})$ is an isomorphism of $\mathbb{C}$-algebras (with $\mathbb{C}$ acting on the left tensor factor) that transports multiplication by the right tensor factor to the standard $\mathbb{C}$-action on the first factor and complex-conjugate multiplication on the second factor (stated without proof in Conrad, 2017, Section 2, proof of Theorem 2.1(i), p. 3).
- Prove that identifying $\mathbb{C} \otimes_{\mathbb{R}} V_{\mathbb{R}} \cong (\mathbb{C} \otimes_{\mathbb{R}} \mathbb{C}) \otimes_{\mathbb{C}} V$ and applying $\mathbb{C} \otimes_{\mathbb{R}} \mathbb{C} \cong \mathbb{C} \times \mathbb{C}$ gives an isomorphism of complex $G$-representations $\mathbb{C} \otimes_{\mathbb{R}} V_{\mathbb{R}} \cong V \oplus \overline{V}$, where $\overline{V}$ is the complex conjugate representation of $V$ (Conrad, 2017, Section 2, proof of Theorem 2.1(i), p. 3).
- Prove that the character of the complex conjugate representation $\overline{V}$ satisfies $\chi_{\overline{V}}(g) = \overline{\chi_V(g)}$ for all $g \in G$ (stated without proof in Conrad, 2017, Section 1, p. 1).
- Prove that the character of the dual representation $V^*$ satisfies $\chi_{V^*}(g) = \overline{\chi_V(g)}$ for all $g \in G$ ([Character of dual representation equals conjugate](../../../../RepresentationTheory/finite-group-representations/characters-of-representations/char-dual-eq-conj.md)).
- Prove that if $\chi_{\overline{V}} = \chi_{V^*}$, then $\overline{V} \cong V^*$ as complex representations of $G$ ([Characters determine finite-dimensional representations](../../../../RepresentationTheory/finite-group-representations/characters-of-representations/characters-determine-representations.md)).

## Sources

Source: J. W. Robbin, [*Real, Complex, and Quarternionic Representations*](https://people.math.wisc.edu/~jwrobbin/angelic/RCH-G.pdf), 10 March 2006, §1, nos. 1–2, p. 1, and §2, Lemma 7, p. 4: the complexification of a restriction of scalars is the sum of the original representation and its complex dual. The notes assume a compact group; the page uses the finite-group case.

Source: B. Conrad, [*Frobenius-Schur indicator*](https://math.stanford.edu/~conrad/210BPage/handouts/realrep.pdf), Math 210B, §2, proof of Theorem 2.1(i), p. 3, for the decomposition with the conjugate representation.
