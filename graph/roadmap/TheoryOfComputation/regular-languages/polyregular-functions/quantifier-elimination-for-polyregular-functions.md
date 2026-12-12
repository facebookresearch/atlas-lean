# Quantifier elimination for polyregular functions

Every polyregular function is a linear preprocessing of the input into a tree of bounded height, followed by a quantifier-free interpretation computed on that tree and its Simon structure.

A string-to-string function is polyregular here when it is a [string-to-string MSO interpretation](string-to-string-mso-interpretation.md), which is how the source treats the class.

**Theorem (Bojańczyk).** For every polyregular function $f \colon \Sigma^* \to \Gamma^*$ there are a [tree grammar](tree-grammar.md) $\mathcal{T}$ with trees over a finite label set, a [linear MSO interpretation](quantifier-free-interpretation.md) $h \colon \Sigma^* \to \mathcal{T}$ and a [quantifier-free interpretation](quantifier-free-interpretation.md) $g \colon \mathcal{T} \to \Gamma^*$ such that

$$\operatorname{yield}(h(w)) = w \quad\text{and}\quad g(t) = f(\operatorname{yield}(t))$$

for every string $w \in \Sigma^*$ and every tree $t \in \mathcal{T}$. Here the trees of $\mathcal{T}$ are regarded as structures through their [Simon structure](simon-structure-of-a-tree.md), and $\operatorname{yield}$ sends a tree to the string of its leaf labels. Equivalently, the diagram with the arrows $h \colon \Sigma^* \to \mathcal{T}$, $\operatorname{yield} \colon \mathcal{T} \to \Sigma^*$, $g \colon \mathcal{T} \to \Gamma^*$ and $f \colon \Sigma^* \to \Gamma^*$ commutes, with $\operatorname{yield} \circ h$ the identity of $\Sigma^*$ and $f \circ \operatorname{yield} = g$.

The theorem is an abstraction of Simon's factorization forest theorem, which encapsulates the properties of factorization trees that are needed: the tree produced by $h$ is a factorization tree of the input for a homomorphism into a finite monoid chosen for the formulas of the interpretation defining $f$, and whether such a formula selects a tuple of positions can be read off the order and labels of the positions and the values of the homomorphism on the infixes between them, quantifier-free in the Simon structure.

## Depends on

- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)
- [Quantifier-free and linear MSO interpretations](quantifier-free-interpretation.md)
- [Simon structure of a tree](simon-structure-of-a-tree.md)
- [Tree grammar](tree-grammar.md)

## Proof depends on

- [Compositionality of monadic second-order logic on strings](compositionality-of-mso-on-strings.md)
- [Simon's factorization forest theorem](simons-factorization-forest-theorem.md)

## Sources

- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Section 2.2, Theorem 2.5 and the paragraph on how the interpretations handle partial functions, and Appendix A (proof from the factorization forest theorem and compositionality, with the factorization trees of bounded height forming a tree grammar and computed by a linear interpretation).
