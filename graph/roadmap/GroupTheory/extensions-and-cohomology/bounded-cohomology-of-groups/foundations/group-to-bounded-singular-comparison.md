# The natural comparison from bounded group to bounded singular cohomology

Let $(X,x_0)$ be a based, path-connected, locally path-connected space with universal covering $p_X\colon\widetilde X\to X$. Use a chosen point over $x_0$ to identify the fundamental group $G_X=\pi_1(X,x_0)$, the group of based loop classes under concatenation, with the deck group: a loop class corresponds to the deck transformation carrying the chosen point to the endpoint of the lifted loop. Products of loops traverse the first factor first. For each integer $n\ge 0$, apply the vertex-label cochain map to the $G_X$-invariant homogeneous bounded bar cochains and descend the resulting invariant cochains along $p_X$. The induced linear map

$$
\theta_X^n\colon H_b^n(G_X,\mathbb R)\longrightarrow H_b^n(X,\mathbb R)
$$

is independent of the choice of orbit representatives and does not increase the canonical seminorm, which is the infimum of the supremum norms of cocycle representatives. If $f\colon(X,x_0)\to(Y,y_0)$ is a based continuous map between such spaces, then

$$
H_b^n(f)\circ\theta_Y^n=\theta_X^n\circ H_b^n(f_*).
$$

Here $f_*$ sends a based loop class to the class of its composite with $f$. The maps $H_b^n(f)$ and $H_b^n(f_*)$ are induced by pulling back cochains along $s\mapsto f\circ s$ and applying $f_*$ to every argument of a homogeneous group cochain, respectively.

## Depends on

- [Bounded cohomology of a discrete group](bounded-cohomology-of-a-group.md)
- [Bounded singular cohomology of a topological space](bounded-singular-cohomology-of-a-topological-space.md)
- [Homogeneous bounded bar cochain complex](homogeneous-bounded-bar-complex.md)
- [Isometric descent of bounded cochains along a universal cover](bounded-cochain-descent.md)
- [The vertex-label map from bounded bar cochains to cover cochains](vertex-label-bounded-comparison.md)

## Proof depends on

- [Relative injectivity of bounded cochains on a universal cover](universal-cover-cochain-injectivity.md)
- [Fundamental lemma of homological algebra for bounded cohomology](fundamental-lemma-of-bounded-cohomology.md)

## Sources

- Roberto Frigerio, Bounded Cohomology of Discrete Groups, Mathematical Surveys and Monographs 227, American Mathematical Society (2017), doi:10.1090/surv/227, arXiv:1610.08339v2, Section 5.2, Corollary 5.3, p. 67; Section 5.5, proof of Corollary 5.11, p. 72.
