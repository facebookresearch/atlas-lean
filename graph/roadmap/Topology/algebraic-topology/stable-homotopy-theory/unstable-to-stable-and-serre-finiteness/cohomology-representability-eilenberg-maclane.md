# Cohomology representability by Eilenberg–MacLane spaces

For every abelian group $G$, integer $n \ge 1$, and CW complex $X$, pulling back the fundamental class $\iota_n \in H^n(K(G, n); G)$ defines a natural bijection $[X, K(G, n)] \xrightarrow{\sim} H^n(X; G)$ (and $[X, K(G, n)]_* \xrightarrow{\sim} \widetilde{H}^n(X; G)$ for based CW complexes).

Let $G$ be an abelian group, let $n \ge 1$, and let $K(G, n)$ be a CW Eilenberg–MacLane space with $\pi_n(K(G, n), *) \cong G$ and $\pi_i(K(G, n), *) = 0$ for all $i \neq n$. By the Hurewicz theorem and the universal coefficient theorem,

$$
H^n(K(G, n); G) \cong \operatorname{Hom}_{\mathbb{Z}}(H_n(K(G, n); \mathbb{Z}), G) \cong \operatorname{Hom}_{\mathbb{Z}}(G, G).
$$

Let $\iota_n \in H^n(K(G, n); G)$ be the **fundamental class** corresponding to $\mathrm{id}_G$. Then for every CW complex $X$, the assignment $[f] \mapsto f^*(\iota_n)$ defines a natural bijection

$$
T \colon [X, K(G, n)] \xrightarrow{\;\sim\;} H^n(X; G),
$$

where $[X, K(G, n)]$ denotes unbased homotopy classes of continuous maps. For every pointed CW complex $(X, x_0)$, restricting to based homotopy classes induces a natural isomorphism $[X, K(G, n)]_* \xrightarrow{\sim} \widetilde{H}^n(X; G)$ (and for $n = 0$, taking $K(G, 0)$ to be $G$ with the discrete topology gives $[X, G] \cong H^0(X; G)$). Moreover, any two CW models of $K(G, n)$ are homotopy equivalent, uniquely up to homotopy fixing the identification on $\pi_n$.

## Depends on

- [Eilenberg–MacLane space](../../homotopy-theory/is-eilenberg-maclane-space.md)
- [CW complexes](../../homotopy-theory/cw-complex.md)
- [Singular cohomology with coefficients in an abelian group](../../homology-cohomology/singular-cohomology-and-cup-products/singular-cohomology-coefficients.md)

## Proof depends on

- [Eilenberg–MacLane space](../../homotopy-theory/is-eilenberg-maclane-space.md)
- [CW complexes](../../homotopy-theory/cw-complex.md)
- [Singular cohomology with coefficients in an abelian group](../../homology-cohomology/singular-cohomology-and-cup-products/singular-cohomology-coefficients.md)
- [First homology is the abelianized fundamental group](../../homology-cohomology/hurewicz-theorem/hurewicz-h1-abelianization.md)
- [Hurewicz theorem for (n−1)-connected spaces, n ≥ 2](../../homology-cohomology/hurewicz-theorem/hurewicz-theorem.md)
- [Hom Universal Coefficient Sequence short Exact](../../../../CategoryTheory/homological-algebra/universal-coefficient-sequences-for-full-hom-coc/hom-universal-coefficient-sequence-short.md)
- [Brown representability for reduced cohomology theories](../generalized-homology-and-cohomology-theories/brown-representability.md)

## Sources

- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Section 4.3, Theorem 4.57, pp. 393–394.
- J. P. May, [*A Concise Course in Algebraic Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), University of Chicago Press, 1999, Chapter 22, Section 2.
