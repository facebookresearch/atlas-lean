# Compatible isomorphisms of the factors give an isomorphism of semidirect products

Let $\varphi_1\colon G_1 \to \operatorname{Aut}(N_1)$ and $\varphi_2\colon G_2 \to \operatorname{Aut}(N_2)$ be homomorphisms of groups, and let $\alpha\colon N_1 \to N_2$ and $\beta\colon G_1 \to G_2$ be isomorphisms with

$$
\alpha \circ \varphi_1(g) = \varphi_2(\beta(g)) \circ \alpha \quad \text{for all } g \in G_1.
$$

Then $(n, g) \mapsto (\alpha(n), \beta(g))$ is an isomorphism $N_1 \rtimes_{\varphi_1} G_1 \to N_2 \rtimes_{\varphi_2} G_2$.

With $N_1 = N_2 = N$ and $G_1 = G_2 = G$ this contains two standard criteria: if, for an automorphism $\alpha$ of $N$, $\varphi_2(q) = \alpha \circ \varphi_1(q) \circ \alpha^{-1}$ for all $q \in G$, take $\beta$ the identity; if $\varphi_1 = \varphi_2 \circ \beta$ for an automorphism $\beta$ of $G$, take $\alpha$ the identity.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Lemmas 3.17 and 3.18, p. 49.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`SemidirectProduct.congr`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SemidirectProduct.lean#L293 "SemidirectProduct.congr").
