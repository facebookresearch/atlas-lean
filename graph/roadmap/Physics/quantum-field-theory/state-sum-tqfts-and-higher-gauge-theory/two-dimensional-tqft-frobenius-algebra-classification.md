# Classification of 2D TQFTs by commutative Frobenius algebras

Evaluation on the oriented circle $S^1$ induces an equivalence of categories between two-dimensional oriented TQFTs over a field $\mathbb{F}$ and finite-dimensional commutative Frobenius algebras over $\mathbb{F}$.

Let $\mathbb{F}$ be a field. A **commutative Frobenius algebra** over $\mathbb{F}$ is a finite-dimensional commutative associative unital $\mathbb{F}$-algebra $(A, \mu, \eta)$ equipped with a linear functional $\varepsilon : A \to \mathbb{F}$ (the **counit**) whose induced bilinear pairing $\beta(a, b) = \varepsilon(\mu(a, b))$ is non-degenerate; equivalently, $(A, \mu, \eta, \Delta, \varepsilon)$ is a commutative algebra and cocommutative coalgebra satisfying the Frobenius relation

$$
(\mu \otimes \mathrm{id}_A) \circ (\mathrm{id}_A \otimes \Delta) = \Delta \circ \mu = (\mathrm{id}_A \otimes \mu) \circ (\Delta \otimes \mathrm{id}_A).
$$

**Theorem (Abrams–Kock classification of 2D oriented TQFTs).** Let $\mathrm{Fun}^\otimes(\mathbf{2Cob}, \mathbf{Vect}_{\mathbb{F}})$ be the category of $2$-dimensional oriented [Atiyah–Segal TQFTs](atiyah-segal-tqft-axioms.md) over $\mathbb{F}$ and monoidal natural transformations, and let $\mathbf{cFrob}_{\mathbb{F}}$ be the category of finite-dimensional commutative Frobenius algebras over $\mathbb{F}$ and Frobenius algebra homomorphisms (which preserve $\mu, \eta, \Delta, \varepsilon$ and are automatically isomorphisms).

1. Evaluating a $2$-dimensional TQFT $Z$ on the circle $S^1$ equips $A = Z(S^1)$ with multiplication $\mu = Z(\text{pair of pants})$, unit $\eta = Z(\text{cap})$, comultiplication $\Delta = Z(\text{reversed pants})$, and counit $\varepsilon = Z(\text{cup})$, making $Z(S^1)$ a finite-dimensional commutative Frobenius algebra over $\mathbb{F}$.
2. The evaluation functor

$$
\mathrm{ev}_{S^1} : \mathrm{Fun}^\otimes(\mathbf{2Cob}, \mathbf{Vect}_{\mathbb{F}}) \xrightarrow{\sim} \mathbf{cFrob}_{\mathbb{F}}, \qquad Z \longmapsto Z(S^1),
$$

is an equivalence of categories.
3. Writing the handle operator $\mathcal{H} = \mu \circ \Delta \in \operatorname{End}_{\mathbb{F}}(A)$, the partition function on the closed oriented surface $\Sigma_g$ of genus $g \ge 0$ is

$$
Z(\Sigma_g) = \varepsilon\bigl(\mathcal{H}^g(\eta(1))\bigr) \in \mathbb{F}.
$$

## Depends on

- [Atiyah–Segal axioms for topological quantum field theories](atiyah-segal-tqft-axioms.md)

## Proof depends on

- [Atiyah–Segal axioms for topological quantum field theories](atiyah-segal-tqft-axioms.md)

## Sources

- [L. Abrams, *Two-dimensional topological quantum field theories and Frobenius algebras*, J. Knot Theory Ramifications 5 (1996), 569–587, Theorem 3](https://doi.org/10.1142/s0218216596000333)
- [J. Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, LMS Student Texts 59, Cambridge University Press (2004), Theorem 3.3.2](https://doi.org/10.1017/CBO9780511615443)
