# Exact sequence relating quasimorphisms and second bounded cohomology

For every discrete group $G$, a canonical four-term exact sequence links $\mathrm{Hom}(G, \mathbb{R})$, $Q^h(G)$, $H^2_b(G, \mathbb{R})$, and $H^2(G, \mathbb{R})$, identifying $Q^h(G) / \mathrm{Hom}(G, \mathbb{R})$ with $EH^2_b(G, \mathbb{R})$.

**Theorem.** For every discrete group $G$, there is a natural exact sequence of real vector spaces

$$
0 \longrightarrow \mathrm{Hom}(G, \mathbb{R}) \longrightarrow Q^h(G) \xrightarrow{\;\delta_h\;} H^2_b(G, \mathbb{R}) \xrightarrow{\;c^2\;} H^2(G, \mathbb{R}),
$$

where for $\phi \in Q^h(G)$ we define the $G$-invariant homogeneous $1$-cochain $\tilde{\phi}(g_0, g_1) = \phi(g_0^{-1} g_1) \in C^1(G, \mathbb{R})^G$ and set $\delta_h(\phi) = [\delta^1 \tilde{\phi}] \in H^2_b(G, \mathbb{R})$. Explicitly, at $(1, g, gh)$,

$$
(\delta^1 \tilde{\phi})(1, g, gh) = \phi(g) + \phi(h) - \phi(gh).
$$

In particular, $\delta_h$ induces a linear isomorphism

$$
\frac{Q^h(G)}{\mathrm{Hom}(G, \mathbb{R})} \cong \frac{Q(G)}{\mathrm{Hom}(G, \mathbb{R}) + \ell^\infty(G, \mathbb{R})} \cong EH^2_b(G, \mathbb{R}) = \ker\bigl(c^2 \colon H^2_b(G, \mathbb{R}) \to H^2(G, \mathbb{R})\bigr).
$$

**Proof outline.** Consider the short exact sequence of cochain complexes

$$
0 \longrightarrow C^\bullet_b(G, \mathbb{R})^G \longrightarrow C^\bullet(G, \mathbb{R})^G \longrightarrow \frac{C^\bullet(G, \mathbb{R})^G}{C^\bullet_b(G, \mathbb{R})^G} \longrightarrow 0,
$$

and its long exact sequence in cohomology. Since $C^0_b(G, \mathbb{R})^G = C^0(G, \mathbb{R})^G = \mathbb{R}$ and $H^1_b(G, \mathbb{R}) = 0$, the connecting sequence reads

$$
0 \longrightarrow H^1(G, \mathbb{R}) \longrightarrow H^1\!\left(\frac{C^\bullet(G, \mathbb{R})^G}{C^\bullet_b(G, \mathbb{R})^G}\right) \xrightarrow{\;\delta\;} H^2_b(G, \mathbb{R}) \xrightarrow{\;c^2\;} H^2(G, \mathbb{R}).
$$

A $G$-invariant $1$-cochain $f \in C^1(G, \mathbb{R})^G$ corresponds bijectively to $\phi(g) = f(1, g)$ via $f(g_0, g_1) = \phi(g_0^{-1}g_1)$, and $\delta^1 f$ is bounded if and only if $\phi \in Q(G)$; hence the middle term is $Q(G) / \ell^\infty(G, \mathbb{R})$. By the homogenization theorem, $Q(G) = Q^h(G) \oplus \ell^\infty(G, \mathbb{R})$, identifying $Q(G) / \ell^\infty(G, \mathbb{R}) \cong Q^h(G)$ and $H^1(G, \mathbb{R}) \cong \mathrm{Hom}(G, \mathbb{R})$.

## Depends on

- [Bounded cohomology of a discrete group](../foundations/bounded-cohomology-of-a-group.md)
- [Comparison map from bounded to ordinary group cohomology](../foundations/comparison-map-and-exact-bounded-cohomology.md)
- [Homogeneous quasimorphism](homogeneous-quasimorphism.md)

## Proof depends on

- [Vanishing of first bounded cohomology with trivial real coefficients](../foundations/first-bounded-cohomology-trivial-coefficients-vanishes.md)
- [Homogenization of a quasimorphism](homogenization-of-a-quasimorphism.md)

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 2, Proposition 2.8, Corollary 2.11, and Corollary 2.12.
- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Theorem 2.50.
