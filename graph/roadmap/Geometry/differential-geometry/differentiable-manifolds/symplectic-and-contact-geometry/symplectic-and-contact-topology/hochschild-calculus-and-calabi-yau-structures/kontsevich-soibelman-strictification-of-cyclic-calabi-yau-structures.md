# Kontsevich–Soibelman strictification of cyclic Calabi–Yau structures

Over a field of characteristic zero, every proper $A_\infty$-algebra equipped with a right $n$-Calabi–Yau structure is $A_\infty$-quasi-isomorphic to a minimal $A_\infty$-algebra with a strictly cyclic nondegenerate pairing of degree $-n$.

Let $\mathbb K$ be a field of characteristic $0$, let $A$ be a proper, cohomologically unital $A_\infty$-algebra over $\mathbb K$, and let $n \in \mathbb Z$. Suppose $A$ is equipped with a right (proper) $n$-Calabi–Yau structure, represented by a cyclic homology functional $\tilde\tau \in HC_n(A)^\vee$ whose pullback $\tau \in HH_n(A)^\vee$ along $HH_n(A) \to HC_n(A)$ induces a nondegenerate pairing on $H^*(A)$.

Then there exists a minimal $A_\infty$-algebra structure on $H^*(A)$ equipped with a strictly cyclic, graded-symmetric, nondegenerate bilinear pairing $\langle \cdot, \cdot \rangle : H^*(A) \otimes_{\mathbb K} H^*(A) \to \mathbb K[-n]$ of degree $-n$ and an $A_\infty$-quasi-isomorphism $f : H^*(A) \xrightarrow{\sim} A$ pulling back the right $n$-Calabi–Yau class $[\tilde\tau]$ to the canonical cyclic trace of $\langle \cdot, \cdot \rangle$.

## Depends on

- [Kadeishvili's minimal-model theorem and the tree formula](../a-infinity-structures-and-homological-perturbation/kadeishvili-minimal-model-theorem-and-tree-formula.md)
- [Cyclic $A_\infty$-algebras and proper Calabi–Yau pairings](cyclic-a-infinity-algebras-and-weak-proper-calabi-yau-structures.md)

## Proof depends on

- [Kadeishvili's minimal-model theorem and the tree formula](../a-infinity-structures-and-homological-perturbation/kadeishvili-minimal-model-theorem-and-tree-formula.md)
- [Cyclic $A_\infty$-algebras and proper Calabi–Yau pairings](cyclic-a-infinity-algebras-and-weak-proper-calabi-yau-structures.md)

## Expansion

Breaking this theorem into intermediate results requires:

- **Formal non-commutative symplectic geometry on $T^c(V[1])$:** representing cyclic chains as non-commutative differential forms $\Omega^*_{\mathrm{cyc}}(V)$ and interpreting a closed nondegenerate $2$-form of degree $2 - n$ on the formal pointed manifold associated to $V = H^*(A)[1]$ as a cyclic $A_\infty$-structure;
- **Non-commutative Darboux theorem (Moser argument):** constructing a formal $A_\infty$-automorphism (change of coordinates on $\overline{T}^c(V[1])$) over $\operatorname{char}(\mathbb K) = 0$ that brings a closed nondegenerate cyclic $2$-form into constant-coefficient Darboux normal form (Cho–Lee 2010);
- **Comparison of cyclic homology functionals and closed cyclic $2$-forms:** matching the dual cyclic complex $(CC_*(A)[u^{-1}], b + uB)^\vee$ with the Kontsevich–Soibelman de Rham complex of closed cyclic $2$-forms and transferring the class along the Kadeishvili minimal-model quasi-isomorphism.

## Sources

- M. Kontsevich and Y. Soibelman, *Notes on $A_\infty$-algebras, $A_\infty$-categories and non-commutative geometry*, Springer, 2009, Theorem 10.2.2 (From functionals to scalar products), [doi:10.1007/978-3-540-68030-7_6](https://doi.org/10.1007/978-3-540-68030-7_6).
- C.-H. Cho and S. Lee, *Notes on Kontsevich–Soibelman's theorem about cyclic $A_\infty$-algebras*, Int. Math. Res. Not. IMRN (2011), no. 22, 5132–5166, Theorem 1.1, [doi:10.1093/imrn/rnq191](https://doi.org/10.1093/imrn/rnq191).
- K. Costello, *Topological conformal field theories and Calabi–Yau categories*, Adv. Math. 210 (2007), 165–214, §7, [doi:10.1016/j.aim.2006.06.004](https://doi.org/10.1016/j.aim.2006.06.004).
