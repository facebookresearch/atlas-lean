# An extension with complete kernel is a direct product

Let $E$ be a group and $N$ a [normal subgroup](../../group-basics/normal-subgroup.md) of $E$ that is [complete](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/complete-group.md): $Z(N) = 1$ and every automorphism of $N$ is inner. Let $C = C_E(N) = \{g \in E : gn = ng \text{ for all } n \in N\}$ be the [centralizer](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md) of $N$. Then $C$ is normal in $E$, $N \cap C = 1$ and $NC = E$, so $E$ is the [internal direct product](../../group-basics/products-and-standard-examples/internal-direct-product-criterion.md) of $N$ and $C$. In particular the [extension](group-extension.md) $1 \to N \to E \to E/N \to 1$ [splits](splitting-of-a-group-extension.md), with the [quotient map](../../group-basics/quotient-group.md) identifying $C$ with $E/N$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Proposition 3.22, p. 51.
