# Heegner points are rational over the Hilbert class field

Let $K \subset \mathbb{C}$ be an imaginary quadratic field and $N \ge 1$ an integer whose prime factors all split in
$K$, let $\mathcal{N}$ be an ideal of $\mathcal{O}_K$ with $\mathcal{O}_K/\mathcal{N}$ cyclic of order $N$, and let
$x_1 \in X_0(N)(\mathbb{C})$ be the point of the cyclic $N$-isogeny
$\mathbb{C}/\mathcal{O}_K \to \mathbb{C}/\mathcal{N}^{-1}$ ([complex points of $X_0(N)$](complex-points-of-x0-n-as-cyclic-isogenies.md)).
Let $K_1 \subset \mathbb{C}$ be the [Hilbert class field](../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/is-hilbert-class-field.md)
of $K$. Then $x_1$ is a point of $X_0(N)(K_1)$.

## Expansion

This node is still to be broken down. A good expansion states and links the moduli argument, which replaces the
coordinates $(j(\tau), j(N\tau))$ of the plane model cut out by the $N$-th modular polynomial: that model is singular
(Darmon, p. 18, and the proof of Theorem 3.6, p. 33, which works in "the singular plane model"), and Heegner points
can lie at its singular points, so the $j$-invariants alone do not show that $x_1$ is fixed by every automorphism
fixing $K_1$. The steps:

- the curve $A = \mathbb{C}/\mathcal{O}_K$ has complex multiplication by $\mathcal{O}_K$, and $j(A) \in K_1$, so $A$ and its
  torsion are defined over $\overline{\mathbb{Q}}$ (the $j$-invariant page under Proof depends on); the point $x_1$ is the
  pair $(A, C)$ with $C = \mathcal{N}^{-1}/\mathcal{O}_K$, the kernel of the isogeny, an $\mathcal{O}_K$-submodule of the
  torsion $K/\mathcal{O}_K$ of $A$;
- for $\sigma \in \operatorname{Aut}(\mathbb{C}/K_1)$, the [main theorem of complex multiplication](../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/main-theorem-of-complex-multiplication.md)
  gives a finite idèle $s$ with Artin image $\sigma|_{K^{\mathrm{ab}}}$ and a quasi-isogeny $\alpha \colon A \to \sigma A$ with
  $\alpha(s^{-1}x) = \sigma(x)$ on $V_f(A)$; as $\sigma$ fixes $K_1$, $s \in K^\times \widehat{\mathcal{O}}_K^\times$, and
  replacing $s$ by $s/k$ for $k \in K^\times$ (and $\alpha$ by $\alpha \circ k^{-1}$) one may take $s$ a unit idèle,
  $s \in \widehat{\mathcal{O}}_K^\times$ (worked out here);
- a unit idèle preserves $T_f(A) = \widehat{\mathcal{O}}_K$ and the $\mathcal{O}_K$-submodule $\mathcal{N}^{-1}/\mathcal{O}_K$ of
  $V_f(A)/T_f(A)$; so $\alpha$ carries $T_f(A)$ onto $T_f(\sigma A) = \sigma(T_f(A))$ and is an isomorphism, and it
  carries $C$ onto $\sigma(C)$; hence the pair $(\sigma A, \sigma C)$ is isomorphic to $(A, C)$ (worked out here);
- the remaining step relates Shimura's model of $X_0(N)$ over $\mathbb{Q}$, on the modular curve page, to the moduli
  description of the complex points page: for $\sigma \in \operatorname{Aut}(\mathbb{C})$, $\sigma$ sends the point of
  $(A, C)$ to the point of $(\sigma A, \sigma C)$, Darmon's description of $X_0(N)$ as "the solution to the (coarse)
  moduli problem of classifying pairs $(A, C)$" (p. 18). Then $\sigma(x_1) = x_1$ for every
  $\sigma \in \operatorname{Aut}(\mathbb{C}/K_1)$, so $x_1 \in X_0(N)(K_1)$.

## Depends on

- [Complex points of $X_0(N)$ as cyclic $N$-isogenies](complex-points-of-x0-n-as-cyclic-isogenies.md), for $x_1$
- [Hilbert class field of a number field](../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/is-hilbert-class-field.md), for $K_1$
- [The Heegner isogeny is cyclic of degree `N`](../heegner-point-construction/heegner-isogeny-is-add-cyclic-ker.md), for the cyclic kernel of order $N$ in the description of $x_1$

## Proof depends on

- [Main theorem of complex multiplication for elliptic curves](../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/main-theorem-of-complex-multiplication.md), for the action of $\operatorname{Aut}(\mathbb{C}/K_1)$ on the torsion of $\mathbb{C}/\mathcal{O}_K$ through a unit idèle
- [The $j$-invariant of a CM lattice generates the Hilbert class field](../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/hilbert-class-field-generated-by-j.md), for $j(\mathcal{O}_K) \in K_1$, so that $\mathbb{C}/\mathcal{O}_K$ is defined over $\overline{\mathbb{Q}}$
- [Kernel of an induced map of additive quotients](../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/factoring-homomorphisms-through-quotients/kernel-of-an-induced-map-of-additive-quotients.md), for the kernel $C$ of the map between the two lattice quotients
- [Quotient module](../../../Algebra/modules/quotient-module.md), for the $\mathcal{O}_K$-module structure on $K/\mathcal{O}_K$

The rest of its proof is that of the sources below, as the Expansion describes.

## Sources

- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: p. 18 (the proof sketch of Theorem 2.10: $X_0(N)$ "is the solution to the (coarse) moduli
  problem of classifying pairs $(A, C)$ where $A$ is an elliptic curve and $C$ is a cyclic subgroup of $A$ of order
  $N$", and its plane model in $(j(\tau), j(N\tau))$, "albeit one which is highly singular"); Theorem 3.5 and
  Theorem 3.6 with its proof, p. 33 ("By Theorem 3.5, both $j(\tau)$ and $j(N\tau)$ belong to a ring class field $H$ of
  $K$ associated to the order $\mathcal{O}_\tau \cap \mathcal{O}_{N\tau}$. Hence $\Phi_N(\tau)$ is the image of a point in
  $X_0(N)(H)$ (its coordinates are given by $(j(\tau), j(N\tau))$ in the singular plane model of $X_0(N)$ given by
  the $N$-th modular polynomial)"), whose passage from the coordinates to the point the Expansion replaces.
- B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and arithmetic* (Durham, 1989),
  London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991, 235–256: §1, p. 235 ("The theory of complex
  multiplication shows that the point $x_1$ is rational over $K_1$, the Hilbert class field of $K$.").
- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320:
  Chapter I, §1, p. 226 ($X_0(N)$ over $\mathbb{Q}$ as the curve of cyclic $N$-isogenies $E \to E'$, whose function field
  is generated by $j(E)$ and $j(E')$), and §3, p. 227 (Heegner points are "all rational over the Hilbert class field
  $H = K(j(E))$ of $K$").
