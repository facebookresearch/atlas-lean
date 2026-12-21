# Ultraproduct of subfields with prime-divisible extension degrees is relatively algebraically closed

Let $L$ be one of the [fields](../../../../Algebra/rings-and-fields/field.md) $\mathbb{C}$, $\widetilde{\mathbb{F}_p(t)}$ (the algebraic closure of $\mathbb{F}_p(t)$), $\mathbb{R}$, or $\mathbb{Q}_p$, let $P$ be the set of all prime numbers different from the characteristic of $L$, and for each $q \in P$ let $K_q \subseteq L$ be a [subfield](../../../../Algebra/rings-and-fields/subfield.md) such that every finite intermediate field $K_q \subseteq H \subseteq L$ satisfies $[H : K_q] = 1$ or $q \mid [H : K_q]$. Let $\mathcal{U}$ be a nonprincipal ultrafilter on $P$, let $\mathbb{K} = \prod_{q \in P} K_q / \mathcal{U}$ be the ultraproduct of the fields $K_q$, and let $L^{\mathcal{U}} = \prod_{q \in P} L / \mathcal{U}$ be the ultrapower of $L$. The canonical map $\iota : \mathbb{K} \to L^{\mathcal{U}}$ sends the class of a family $(a_q)_{q \in P}$ with $a_q \in K_q$ to the class of the same family in $L^{\mathcal{U}}$; it is an injective ring homomorphism, and the page identifies $\mathbb{K}$ with the subfield $\iota(\mathbb{K})$ of $L^{\mathcal{U}}$. Then $\mathbb{K}$ is relatively algebraically closed in $L^{\mathcal{U}}$: every element of $L^{\mathcal{U}}$ that is [algebraic](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-element-and-algebraic-extension.md) over $\iota(\mathbb{K})$ belongs to $\iota(\mathbb{K})$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Subfield](../../../../Algebra/rings-and-fields/subfield.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Degree of a field extension](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
- [Algebraic element](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-element-and-algebraic-extension.md)
- [Coe eq coe iff](../../categoricity-and-stability/diagonal-embeddings-into-ultrapowers/coe-eq-coe-iff.md)

## Proof depends on

- [The degree of a simple algebraic extension is the degree of the minimal polynomial](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-simple-algebraic-extension.md)
- [Testing truth on an ultrafilter-large set](../../first-order-structures-and-their-theories/ultraproducts-and-o-s-theorem/testing-truth-on-an-ultrafilter-large-set.md)

## Sources

- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509-532, 2025, doi:10.1017/jsl.2023.73, <https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/FD28F4C52FA9926B68BF4278DDEE2751/S0022481223000737a.pdf/finite_undecidability_in_nip_fields.pdf>: §2, proof of Corollary 2.2, p. 512.
- B. Tyrrell, *Undecidability in some Field Theories*, DPhil thesis, University of Oxford, March 2023, <https://ora.ox.ac.uk/objects/uuid:3f8d7c47-a54a-4f27-b156-d1116b11b92f/files/d02870w51w>: §3.1, proof of Corollary 3.1.3, p. 41.
- M. Ziegler, "Some Undecidable Field Theories" (English translation by M. Beeson of *Einige unentscheidbare Körpertheorien*, 1982 (not read; unverified)), <https://www.michaelbeeson.com/research/papers/Ziegler.pdf>: §1, proof of Corollary 1, p. 2 (with translator's footnote 3).
