# A based map $f\colon (S^k, s_0) \to (X, x_0)$ represents zero in $\pi_k(X, x_0)$ iff $f$ extends to a continuous map $D^{k+1} \to X$

Let $k \ge 1$, let $X$ be a topological space and $x_0 \in X$. Let $S^k \subseteq D^{k+1} \subseteq \mathbb{R}^{k+1}$ be the unit sphere and closed unit ball, with basepoint $s_0 \in S^k$. Let $f\colon S^k \to X$ be continuous with $f(s_0) = x_0$, and regard $[f]$ as an element of $\pi_k(X, x_0)$. Then $[f]$ is the identity element of $\pi_k(X, x_0)$ if and only if there is a continuous map $F\colon D^{k+1} \to X$ with $F|_{S^k} = f$.

## Proof sketch

By the description of $\pi_k(X, x_0)$ by based maps of $S^k$, $[f] = 0$ iff $f$ is homotopic through based maps to the constant map at $x_0$. If $F$ extends $f$, then $f_t(x) = F((1-t)x + ts_0)$ is such a homotopy. Conversely, suppose $f_t$ is a based homotopy from $f$ to the constant map. Define $q\colon S^k \times I \to D^{k+1}$ by $q(x,t) = (1-t)x$. Its domain is compact by the Heine–Borel theorem, and $q$ is a continuous surjection onto a Hausdorff space, hence a quotient map. Its only nontrivial fibre is $S^k \times \{1\}$, on which $(x,t) \mapsto f_t(x)$ is constant. By the universal property of quotient maps, it factors through a continuous $F$ on $D^{k+1}$ extending $f$.

## Expansion

A good expansion of this node links each result it uses: Closed unit disc $D^n = \{x \in \mathbb{R}^n : x_1^2 + \dots + x_n^2 \le 1\}$ with the subspace topology from the Euclidean topology on $\mathbb{R}^n$; Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate; For $n \ge 1$, $\pi_n(X, x_0)$ is in natural bijection with based homotopy classes of maps $(S^n, s_0) \to (X, x_0)$, via $I^n/\partial I^n \cong S^n$; in particular $[f] = 0$ iff $f$ is homotopic through based maps to the constant map; Closed map lemma: a continuous map from a compact space to a Hausdorff space is a closed map, so a continuous surjection from a compact space onto a Hausdorff space is a quotient map.

## Depends on

- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [Topological space](../../../topological-spaces/topological-space.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../metric-spaces/heine-borel.md)
- [A function on the target of a quotient map is continuous iff its composite with the quotient map is continuous](../../../topological-spaces/inducing-maps-embeddings-and-quotient-maps/quotient-map-universal-property.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
