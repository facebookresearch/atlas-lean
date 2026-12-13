# Wreath products realize sequential composition

Running one forest algebra morphism on a forest and a second one on the same forest relabelled by the first one's values is exactly a single morphism into the wreath product.

Let $A$ be a finite alphabet, $A^\Delta = (H_A, V_A)$ the free [forest algebra](forest-algebra.md) on $A$, and $\alpha \colon A^\Delta \to (G, W)$ a morphism of forest algebras whose horizontal monoid $G$ is finite, so that $A \times G$ is again a finite alphabet. The *subforest* of a node of a forest is the forest made of the subtrees of its children, empty when the node is a leaf. For a forest $t$ over $A$, let $t^\alpha$ be the forest over $A \times G$ with the same nodes as $t$ in which a node labelled $a$ in $t$ gets the label $(a, g)$, where $g$ is the value of $\alpha$ on the subforest of that node in $t$. Given a second morphism $\beta \colon (A \times G)^\Delta \to (H, V)$, the *sequential composition* of $\alpha$ and $\beta$ is the map

$$\alpha \otimes \beta \colon H_A \to G \times H, \qquad t \mapsto (\alpha(t), \beta(t^\alpha)).$$

**Theorem.** For every pair of forest algebra morphisms $\alpha \colon A^\Delta \to (G, W)$, with $G$ finite, and $\beta \colon (A \times G)^\Delta \to (H, V)$, there is a morphism from $A^\Delta$ into the [wreath product](wreath-product-of-forest-algebras.md) $(G, W) \circ (H, V)$ whose restriction to forests is the sequential composition $\alpha \otimes \beta$. Conversely, every morphism from a free forest algebra $A^\Delta$ into a wreath product $(G, W) \circ (H, V)$ with $G$ finite is realized in this way by the sequential composition of two such morphisms.

## Depends on

- [Forest algebra](forest-algebra.md)
- [Wreath product of forest algebras](wreath-product-of-forest-algebras.md)

## Proof depends on

- [Forest algebra](forest-algebra.md)
- [Wreath product of forest algebras](wreath-product-of-forest-algebras.md)

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 2 (the subforest of a node), Section 4.3 (the relabelling $t^\alpha$ and the sequential composition $\alpha \otimes \beta$) and Theorem 4.2 with its proof. The source states the theorem with no finiteness hypothesis; the page requires $G$ finite, which its relabelling needs, since the source reads $t^\alpha$ as the relabelling $t[L_1, \dots, L_k]$ for $G = \{g_1, \dots, g_k\}$ and $L_i = \alpha^{-1}(g_i)$, and $(A \times G)^\Delta$ is a free forest algebra only over a finite alphabet.
