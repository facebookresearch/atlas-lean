# Quantifier elimination for polyregular functions

Every polyregular function is a linear preprocessing of the input into a tree of bounded height, followed by a quantifier-free interpretation computed on that tree and its Simon structure.

A string-to-string function is polyregular here when it is a [string-to-string MSO interpretation](string-to-string-mso-interpretation.md), which is how the source treats the class.

**Theorem (Bojańczyk).** For every polyregular function $f \colon \Sigma^* \to \Gamma^*$ there are a [tree grammar](tree-grammar.md) $\mathcal{T}$ all of whose trees have their leaves labeled by letters of $\Sigma$, a [linear MSO interpretation](quantifier-free-interpretation.md) $h$ from $\Sigma^*$ to $\mathcal{T}$ and a [quantifier-free interpretation](quantifier-free-interpretation.md) $g \colon \mathcal{T} \to \Gamma^*$ such that

$$\operatorname{yield}(h(w)) = w \quad\text{and}\quad g(t) = f(\operatorname{yield}(t))$$

for every nonempty string $w \in \Sigma^*$ and every tree $t \in \mathcal{T}$. Here the trees of $\mathcal{T}$ are regarded as structures through their [Simon structure](simon-structure-of-a-tree.md), and $\operatorname{yield}$ sends a tree to the string of its leaf labels. Equivalently, the diagram with the arrows $h$, $\operatorname{yield} \colon \mathcal{T} \to \Sigma^*$, $g$ and $f$ commutes, with $\operatorname{yield} \circ h$ the identity on nonempty strings and $f \circ \operatorname{yield} = g$.

The statement is restricted to nonempty strings because every tree has a leaf, so its yield is nonempty; the source draws the diagram with all of $\Sigma^*$. The condition on the leaf labels is what the source's proof provides, since it takes for $\mathcal{T}$ the factorization trees of bounded height, whose leaves are letters; it is what makes $f(\operatorname{yield}(t))$ defined.

## Depends on

- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)
- [Quantifier-free and linear MSO interpretations](quantifier-free-interpretation.md)
- [Simon structure of a tree](simon-structure-of-a-tree.md)
- [Tree grammar](tree-grammar.md)

## Proof depends on

- [Simon's factorization forest theorem](simons-factorization-forest-theorem.md)

## Expansion

The source proves the theorem in Appendix A from three ingredients that need pages of their own, each with a settling source, before this page can be a statement task:

- compositionality of MSO on strings (Lemma A.1 of the source: for finitely many MSO formulas there is a homomorphism into a finite monoid such that satisfaction by a string with distinguished positions depends only on the order and labels of the positions and the homomorphism's values on the intervals between them), which the source calls a standard result and states without proof or citation;
- the facts the source cites from M. Bojańczyk, "Factorization forests", *Developments in Language Theory* 2009, LNCS 5583, 1–17: a factorization tree can be computed by a linear interpretation (Section 4 there), and the information that decides the formulas can be recovered by quantifier-free formulas in the Simon structure of the factorization tree (proof of Theorem 2 there);
- the fact that the factorization trees of bounded height form a tree grammar, which the source calls easily seen, together with the passage from the factorization forests of [Simon's factorization forest theorem](simons-factorization-forest-theorem.md) to the labeled factorization trees that the source uses.

## Sources

- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Section 2.2, Theorem 2.5 and the paragraph on how the interpretations handle partial functions, and Appendix A (the proof, with the three ingredients above).
