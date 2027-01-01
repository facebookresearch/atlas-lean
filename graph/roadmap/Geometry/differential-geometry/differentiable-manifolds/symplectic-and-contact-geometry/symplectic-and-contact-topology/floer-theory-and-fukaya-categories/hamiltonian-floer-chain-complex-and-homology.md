# Hamiltonian Floer chain complex and invariance of Floer homology

Counting isolated finite-energy Floer cylinders between nondegenerate one-periodic Hamiltonian orbits defines a differential $\partial$ with $\partial^2 = 0$ over the Novikov ring whose homology $HF_*(M, \omega; \Lambda_\omega)$ is independent of the Hamiltonian and almost complex structure.

Let $(M, \omega)$ be a closed $2n$-dimensional symplectic manifold ($n \ge 1$). Assume $(M, \omega)$ is semipositive (for general closed symplectic manifolds, virtual perturbations over $\mathbb Q$ replace regular $J$). Let $H : S^1 \times M \to \mathbb R$ be a smooth nondegenerate $1$-periodic Hamiltonian (every $1$-periodic orbit of $X_{H_t}$ is nondegenerate; hence the set $\mathcal P(H)$ of contractible $1$-periodic orbits is finite) and let $J = \{J_t\}_{t \in S^1}$ be a regular loop of $\omega$-compatible almost complex structures.

1. Grade each capped contractible $1$-periodic orbit $\tilde x = [x, \bar x]$ by $|\tilde x| = n + \mu_{\mathrm{CZ}}(\tilde x) \in \mathbb Z$ (matching $\operatorname{ind}_{\mathrm{Morse}}(p)$ for a $C^2$-small autonomous Morse function). The **Floer chain group** $CF_k(H, J; \Lambda_\omega)$ consists of formal sums $\sum c_{\tilde x}\,\tilde x$ over orbits with $|\tilde x| = k$ that are finite below every action threshold:

    $$
    \#\bigl\{\tilde x : c_{\tilde x} \neq 0,\; \mathcal A_H(\tilde x) \le C\bigr\} < \infty \qquad (\forall C \in \mathbb R).
    $$

    It is a free $\Lambda_\omega$-module of rank $\#\mathcal P(H)$ under the recapping action $e^A \cdot [x, \bar x] = [x, \bar x \# (-A)]$ of degree $-2c_1(A)$ (which raises action by $+\omega(A)$).

2. The **Floer boundary operator** $\partial : CF_k(H, J) \to CF_{k-1}(H, J)$ (over $\Lambda_\omega$) is defined on generators by

    $$
    \partial(\tilde x_+) = \sum_{|\tilde x_-| = k - 1} n(\tilde x_-, \tilde x_+)\,\tilde x_-,
    $$

    where $n(\tilde x_-, \tilde x_+)$ is the signed (or mod-$2$) count of isolated finite-energy Floer cylinders (modulo $\mathbb R$-translation) from $\tilde x_-$ to $\tilde x_+$ (index $|\tilde x_+| - |\tilde x_-| = 1$). For any $C \in \mathbb R$, trajectories with $\mathcal A_H(\tilde x_-) \le C$ have bounded energy $E(u) \le C - \mathcal A_H(\tilde x_+)$, so Gromov–Floer compactness ensures only finitely many terms appear below action $C$ and $\partial(\tilde x_+) \in CF_{k-1}$. Compactness and gluing for index-$2$ moduli spaces show that boundaries consist of broken trajectories, giving $\partial^2 = 0$.

3. **Continuation invariance:** For any two regular pairs $(H^\alpha, J^\alpha)$ and $(H^\beta, J^\beta)$, counting index-$0$ solutions of the $s$-dependent Floer equation along a homotopy $(H_s, J_s)$ defines a chain map

    $$
    \Phi^{\alpha\beta} : CF_*(H^\alpha, J^\alpha) \to CF_*(H^\beta, J^\beta)
    $$

    whose induced map on homology is a canonical isomorphism independent of the homotopy. Thus $HF_*(M, \omega; \Lambda_\omega)$ is an invariant of $(M, \omega)$.

## Depends on

- [Gromov compactness theorem](../pseudoholomorphic-curves-and-gromov-witten-theory/compactness-of-stable-holomorphic-maps.md)
- [Novikov rings and Novikov fields in symplectic topology](novikov-rings-and-novikov-fields.md)
- [Symplectic action functional and Floer's equation](symplectic-action-functional-and-floer-equation.md)
- [Conley–Zehnder index and Fredholm index of Floer cylinders](conley-zehnder-index-and-floer-fredholm-theory.md)

## Proof depends on

- [Gromov compactness theorem](../pseudoholomorphic-curves-and-gromov-witten-theory/compactness-of-stable-holomorphic-maps.md)
- [Novikov rings and Novikov fields in symplectic topology](novikov-rings-and-novikov-fields.md)
- [Symplectic action functional and Floer's equation](symplectic-action-functional-and-floer-equation.md)
- [Conley–Zehnder index and Fredholm index of Floer cylinders](conley-zehnder-index-and-floer-fredholm-theory.md)
- [Sums that are finite below every action level form a free module over the Novikov ring](sums-finite-below-every-action-level.md), for the chain module in item 1
- [Bounded-loss counts act on completed Novikov sums](bounded-loss-counts-act-on-completed-novikov-sums.md) and [Composition and chain equations for filtered counts](composition-and-chain-equations-for-filtered-counts.md), for the algebra in items 2 and 3

## Expansion

The algebra has pages of its own: a count of Floer cylinders defines a linear map over the Novikov ring as soon as it is finite below every action level, respects the action and is invariant under recapping, and $\partial^2 = 0$ is then a quadratic relation between the counts. As these pages explain, the module over $\Lambda_\omega$ in item 1 is the module of the sums over all degrees, and $CF_k$ is a subspace of it. The analysis that supplies the counts remains to be split off; an expansion into modular sub-results separates:

- **Exponential decay at nondegenerate ends:** showing finite-energy Floer cylinders converge exponentially to $1$-periodic orbits as $s \to \pm\infty$ (Audin–Damian, §8.9);
- **Transversality for Floer cylinders:** proving comeagerness of regular loops $J_t$ for index $\le 2$ connecting trajectories (Floer–Hofer–Salamon 1995);
- **Gromov–Floer compactness and gluing:** compactifying $0$- and $1$-dimensional moduli spaces by broken trajectories (ruling out sphere bubbles in the semipositive case) and constructing the gluing map from broken index-$1$ pairs to ends of index-$2$ moduli spaces to prove $\partial^2 = 0$;
- **Coherent orientations** (for $\mathbb Z$ or $\mathbb Q$ coefficients) via determinant line bundles of Fredholm operators;
- **Continuation homotopies and chain homotopies** proving $\Phi^{\beta\gamma}\Phi^{\alpha\beta} \simeq \Phi^{\alpha\gamma}$ and $\Phi^{\alpha\alpha} \simeq \operatorname{id}$;
- **Virtual perturbation extension** (Fukaya–Ono 1999; Liu–Tian 1998) removing the semipositivity hypothesis over $\mathbb Q$.

## Sources

- A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989), 575–611, [doi:10.1007/BF01260388](https://doi.org/10.1007/BF01260388).
- H. Hofer and D. Salamon, *Floer homology and Novikov rings*, Progr. Math. 133, Birkhäuser, 1995, 483–524, Theorem 5.1, [doi:10.1007/978-3-0348-9217-9_20](https://doi.org/10.1007/978-3-0348-9217-9_20).
- M. Audin and M. Damian, *Morse Theory and Floer Homology*, Universitext, Springer, 2014, [doi:10.1007/978-1-4471-5496-9](https://doi.org/10.1007/978-1-4471-5496-9), Chapters 8–11 (Construction and invariance of Hamiltonian Floer homology).
