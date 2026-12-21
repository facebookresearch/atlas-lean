# Stiefel–Whitney obstruction and classification of Spin structures

A smooth manifold admits a spin structure if and only if its first and second Stiefel–Whitney classes vanish ($w_1(TM) = 0$ and $w_2(TM) = 0$), and when they vanish the isomorphism classes of spin structures for a fixed orientation form an affine torsor over $H^1(M; \mathbb{Z}/2\mathbb{Z})$.

Let $M$ be a smooth paracompact $n$-dimensional manifold ($n \ge 1$) with tangent bundle $TM$ and mod-$2$ Stiefel–Whitney classes $w_k(TM) \in H^k(M; \mathbb{Z}/2\mathbb{Z})$.

**Theorem (Haefliger).**

1. **Orientability obstruction:** $M$ is orientable if and only if $w_1(TM) = 0 \in H^1(M; \mathbb{Z}/2\mathbb{Z})$.
2. **Spin obstruction:** Given an orientation on $M$ (so $w_1(TM) = 0$), $(M, g)$ admits a spin structure if and only if its second Stiefel–Whitney class vanishes:

$$
w_2(TM) = 0 \in H^2(M; \mathbb{Z}/2\mathbb{Z}).
$$

(Equivalently, for a good open cover $\{U_\alpha\}$ on which $P_{\mathrm{SO}(n)}(M)$ has transition functions $g_{\alpha\beta} : U_\alpha \cap U_\beta \to \mathrm{SO}(n)$, choosing lifts $\tilde{g}_{\alpha\beta} : U_\alpha \cap U_\beta \to \mathrm{Spin}(n)$ defines a Čech $2$-cocycle $c_{\alpha\beta\gamma} = \tilde{g}_{\alpha\beta}\tilde{g}_{\beta\gamma}\tilde{g}_{\gamma\alpha} \in \{\pm 1\}$ representing $w_2(TM) \in \check{H}^2(M; \mathbb{Z}/2\mathbb{Z}) \cong H^2(M; \mathbb{Z}/2\mathbb{Z})$.)

3. **Classification of spin structures:** Whenever $w_1(TM) = 0$ and $w_2(TM) = 0$, the cohomology group $H^1(M; \mathbb{Z}/2\mathbb{Z})$ acts simply transitively on the set of isomorphism classes of spin structures on the oriented manifold $(M, g)$. In particular, every simply connected spin manifold admits a unique spin structure up to isomorphism.

## Expansion

A proof requires establishing the following algebraic-topology prerequisites before decomposing into leaf theorem pages:

1. **Stiefel–Whitney classes of real vector bundles:** Construction and axioms of $w_k(E) \in H^k(M; \mathbb{Z}/2\mathbb{Z})$, including characterization of orientability by $w_1(E) = 0$.
2. **Čech cohomology of principal bundles and comparison with singular cohomology:** The nonabelian Čech exact sequence $H^1(M; \mathbb{Z}/2\mathbb{Z}) \to H^1(M; \mathrm{Spin}(n)) \to H^1(M; \mathrm{SO}(n)) \xrightarrow{\delta} H^2(M; \mathbb{Z}/2\mathbb{Z})$ attached to $1 \to \mathbb{Z}/2\mathbb{Z} \to \mathrm{Spin}(n) \to \mathrm{SO}(n) \to 1$, together with the Čech-to-singular isomorphism on paracompact manifolds.
3. **Rank one:** For $n=1$, use $\mathrm{SO}(1)=\{1\}$ and $\mathrm{Spin}(1)=\{1,-1\}$. Check that the obstruction vanishes and classify the lifts by sign-valued Čech $1$-cocycles modulo coboundaries, giving the $H^1(M;\mathbb Z/2\mathbb Z)$-torsor for the fixed orientation.
4. **Identification of $\delta$ with $w_2$:** For $n\ge 2$, verification on the universal bundle over $B\mathrm{SO}(n)$ (using $\pi_1(\mathrm{SO}(n)) = \mathbb{Z}/2\mathbb{Z}$ for $n \ge 3$, while for $n = 2$ the cover $\mathrm{Spin}(2) \to \mathrm{SO}(2)$ is $z \mapsto z^2$ and $\delta = c_1 \bmod 2 = w_2$) that $\delta([P_{\mathrm{SO}(n)}(M)]) = w_2(TM)$.

## Depends on

- [Spin structure on an oriented Riemannian manifold](spin-structure-on-oriented-riemannian-manifold.md)

## Proof depends on

- [Spin structure on an oriented Riemannian manifold](spin-structure-on-oriented-riemannian-manifold.md)
- [Spin in dimension one](../pin-spin-and-spin-c-groups/spin-in-dimension-one.md)
- [The fundamental group of the rotation group](../pin-spin-and-spin-c-groups/fundamental-group-of-rotations.md)
- [The spin circle and the squaring map](../pin-spin-and-spin-c-groups/spin-circle-and-squaring.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. II (pp. 77–165) (not read; unverified).
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 2.
- A. Haefliger, *Sur l'extension du groupe structural d'un espace fibré*, Comptes Rendus Acad. Sci. Paris 243 (1956), 558–560.
- K. Wernli, [*Lecture notes on spin geometry*](https://arxiv.org/pdf/1911.09766v1), arXiv:1911.09766v1 (2019), §2.3, Definition 2.3.14, Theorems 2.3.15–2.3.16 and (2.86), pp. 66–67, for the obstruction cocycle and the action by sign cocycles.
