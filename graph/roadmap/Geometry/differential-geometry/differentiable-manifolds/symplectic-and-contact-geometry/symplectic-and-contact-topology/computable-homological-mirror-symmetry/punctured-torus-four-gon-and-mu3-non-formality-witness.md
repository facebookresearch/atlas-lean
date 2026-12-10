# Punctured-torus holomorphic $4$-gon and $\mu^3$ non-formality witness

On the once-punctured symplectic $2$-torus $T_0 = T^2 \setminus \{z\}$, three exact simple closed curves meeting pairwise in single points have vanishing consecutive $\mu^2$-products by Spin-sign cancellation while a unique embedded holomorphic quadrilateral avoiding the puncture produces a nonzero $\mu^3$-term, witnessing $A_\infty$ non-formality.

Let $T_0 = T^2 \setminus \{z\}$ be the once-punctured symplectic $2$-torus equipped with an exact Liouville form $\omega = d\lambda$ (and consider also the relative torus $(T^2, z)$ over $\mathbb K[[U]]$ tracking the intersection number $u \cdot z$ with the puncture $z$). Let $X_0 = (\gamma_0, \star_0)$, $X_1 = (\gamma_1, \star_1)$, and $X_2 = (\gamma_2, \star_2)$ be three exact oriented simple closed curves in $T_0$ equipped with nontrivial Spin structures (marked by stars $\star_i$) intersecting pairwise transversely at single points $e_{ij} \in \gamma_i \cap \gamma_j$ with algebraic intersection numbers $(\gamma_0 \cdot \gamma_1) = (\gamma_1 \cdot \gamma_2) = (\gamma_2 \cdot \gamma_0) = 1$, realized by linear curves of slopes $0$, $\infty$, and $1$ in cyclic order avoiding $z$. Perturb $\gamma_1$ to a small Hamiltonian push-off $\gamma_1'$ so that $\mu^1 = 0$ on the full subcategory $\mathcal T = \{X_0, X_1, X_2\}$.

1. **Cancellation of consecutive $\mu^2$-products:** For $\mu^2(e_{01}, e_{20}) \in CF^*(X_2, X_1)$ and $\mu^2(e_{20}, e_{12}) \in CF^*(X_1, X_0)$, the two embedded holomorphic triangles in $T_0$ avoiding the puncture $z$ carry opposite Spin-structure signs ($\epsilon_{1,0} = -1$, $\epsilon_{2,0} = +1$), and every larger immersed triangle pair passing $p(p+1)/2$ times over $z$ likewise cancels pairwise ($\epsilon_{1,p} + \epsilon_{2,p} = 0$ for all $p \ge 0$). Thus

$$
\mu^2_{\mathcal T}(e_{01}, e_{20}) = 0, \qquad \mu^2_{\mathcal T}(e_{20}, e_{12}) = 0.
$$

2. **Unique embedded $4$-gon term in $\mu^3$:** In the exact punctured torus $T_0$ (setting $U = 0$), there is a unique rigid embedded holomorphic quadrilateral ($4$-gon) with positive symplectic area and boundary on $(\gamma_1, \gamma_2, \gamma_0, \gamma_1')$ avoiding the puncture $z$, contributing $\epsilon_{3,0} = -1$ to the identity generator $e_{X_1} \in CF^0(X_1, X_1)$:

$$
\mu^3_{\mathcal F(T_0)}(e_{01}, e_{20}, e_{12}) = -e_{X_1} \neq 0.
$$

In the relative Fukaya category $\mathcal F(T^2, z)$ over $\mathbb K[[U]]$, summing over all immersed quadrilaterals ($p \ge 0$) yields the exact $4$-gon series matching Jacobi's triple-product identity:

$$
\mu^3_{\mathcal F(T^2, z)}(e_{01}, e_{20}, e_{12}) = -\left(\sum_{p=0}^{\infty} (-1)^p (2p + 1) U^{p(p+1)/2}\right) e_{X_1} = -\left(\prod_{m=1}^{\infty} (1 - U^m)^3\right) e_{X_1}.
$$

3. **Non-formality witness and vanishing indeterminacy:** Equip $X_0, X_1, X_2$ with gradings so that the generators have degrees $k_1 = |e_{12}|$, $k_2 = |e_{20}|$, and $k_3 = |e_{01}|$ summing to $k_1 + k_2 + k_3 = 1$ (matching $|\mu^3(e_{01}, e_{20}, e_{12})| = k_1 + k_2 + k_3 - 1 = 0 = |e_{X_1}|$). Because $\mu^1 = 0$, $\mu^2(e_{01}, e_{20}) = 0$, and $\mu^2(e_{20}, e_{12}) = 0$, the triple Massey product $\langle e_{01}, e_{20}, e_{12} \rangle \subset HF^0(X_1, X_1)$ is defined with indeterminacy $e_{01} \cdot HF^{k_1 + k_2 - 1}(X_1, X_0) + HF^{k_2 + k_3 - 1}(X_2, X_1) \cdot e_{12}$. By Poincaré duality on the $1$-dimensional Floer spaces, $HF^*(X_1, X_0)$ is concentrated in degree $1 - |e_{01}| = 1 - k_3 \neq -k_3 = k_1 + k_2 - 1$, and $HF^*(X_2, X_1)$ is concentrated in degree $1 - |e_{12}| = 1 - k_1 \neq -k_1 = k_2 + k_3 - 1$. Both indeterminacy summands therefore vanish identically, so $\langle e_{01}, e_{20}, e_{12} \rangle = \{e_{X_1}\}$ does not contain $0$, proving that the Fukaya $A_\infty$-category $\mathcal F(T_0)$ is not formal.

## Depends on

- [Triple Massey products and the $A_\infty$ non-formality criterion](../a-infinity-structures-and-homological-perturbation/massey-products-and-non-formality-criterion.md)
- [The exact Fukaya $A_\infty$-category and Stasheff relations](../exact-and-wrapped-fukaya-categories/exact-fukaya-category-and-a-infinity-relations.md)
- [Linear Lagrangian branes on the symplectic $2$-torus](linear-lagrangian-branes-on-the-symplectic-two-torus.md)

## Proof depends on

- [Triple Massey products and the $A_\infty$ non-formality criterion](../a-infinity-structures-and-homological-perturbation/massey-products-and-non-formality-criterion.md)
- [The exact Fukaya $A_\infty$-category and Stasheff relations](../exact-and-wrapped-fukaya-categories/exact-fukaya-category-and-a-infinity-relations.md)
- [Linear Lagrangian branes on the symplectic $2$-torus](linear-lagrangian-branes-on-the-symplectic-two-torus.md)

## Sources

- Y. Lekili and T. Perutz, *Fukaya categories of the torus and Dehn surgery*, Proc. Natl. Acad. Sci. USA 108 (2011), 8106–8113, Theorem 1 and equations (6)–(8), [doi:10.1073/pnas.1018918108](https://doi.org/10.1073/pnas.1018918108).
- A. Polishchuk, *Massey and Fukaya products on elliptic curves*, Adv. Theor. Math. Phys. 4 (2000), 1187–1207, §4.4 (Explicit computation of $m_3^F$ and $m_3^H$), [doi:10.4310/atmp.2000.v4.n6.a1](https://doi.org/10.4310/atmp.2000.v4.n6.a1).
- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008, §17j, [doi:10.4171/063](https://doi.org/10.4171/063).
