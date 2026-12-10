# In a semidirect product the acting factor is normal exactly when the action is trivial

Let $H$ and $K$ be groups, let $\varphi\colon K \to \operatorname{Aut}(H)$ be a homomorphism, and let $H \rtimes_\varphi K$ be the semidirect product, with multiplication $(h, k)(h', k') = (h\,\varphi(k)(h'), kk')$. Then the subgroup $1 \times K = \{(1, k) : k \in K\}$ of $H \rtimes_\varphi K$ is normal if and only if $\varphi$ is trivial, that is, $\varphi(k)$ is the identity map of $H$ for every $k \in K$. In that case the multiplication of $H \rtimes_\varphi K$ is that of the direct product $H \times K$.

## Depends on

- [Semidirect product of groups](semidirect-product.md), for $H \rtimes_\varphi K$ and its multiplication
- [Automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md), for $\operatorname{Aut}(H)$
- [Normal subgroup](../../group-basics/normal-subgroup.md), for the normality of $1 \times K$
- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md), for $H \times K$

## Sources

- K. Conrad, [*Semidirect products*](https://kconrad.math.uconn.edu/blurbs/grouptheory/semidirect-product.pdf), Definition 3.1, p. 3 (multiplication), and Theorem 3.11 and proof, p. 7 (normality of the acting factor if and only if the action is trivial).
- F. M. Goodman, [*Algebra: Abstract and Concrete*](https://homepage.divms.uiowa.edu/~goodman/algebrabook.dir/book.2.6.pdf), ed. 2.6, §3.2, Proposition 3.2.3 and Remark 3.2.4, pp. 160–161 (the group law, its two embedded factors, and the trivial-action direct product).
- J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), v4.01, 3.12, p. 48 (when the identity on pairs identifies the direct and semidirect product laws).
