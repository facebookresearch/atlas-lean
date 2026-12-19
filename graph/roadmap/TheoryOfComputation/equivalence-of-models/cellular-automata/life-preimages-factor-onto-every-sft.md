# Every subshift of finite type is a split factor of the preimages of a periodic Game of Life configuration

From any two-dimensional subshift of finite type one can compute a periodic configuration of the Game of Life whose preimages, read in blocks of its periods, map onto the subshift by a block map that has a block-map section.

Let $g : \{0,1\}^{\mathbb{Z}^2} \to \{0,1\}^{\mathbb{Z}^2}$ be the global map of the Game of Life, the two-dimensional [cellular automaton](cellular-automata-on-z-d.md) with the Moore neighborhood in which a live cell survives with two or three live neighbors and a dead cell becomes live with exactly three. Write $\sigma^{\vec v}(x)_{\vec w} = x_{\vec w + \vec v}$ for the shifts. For positive integers $m, n$, a configuration $x$ is *$m \times n$-periodic* if $\sigma^{(m,0)}(x) = \sigma^{(0,n)}(x) = x$ (a [periodic configuration](finite-periodic-and-garden-of-eden-configurations.md)); it is given by its block on $[0, m-1] \times [0, n-1]$.

Let $X \subseteq \{0,1\}^{\mathbb{Z}^2}$ be a set with $\sigma^{(m,0)}(X) = \sigma^{(0,n)}(X) = X$, with $\mathbb{Z}^2$ acting by $(i, j) \cdot y = \sigma^{(mi, nj)}(y)$, and let $Y \subseteq B^{\mathbb{Z}^2}$ be a [subshift](../../undecidable-problems/wang-tiles/aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md). A *block map* $h$ from $(X, m\mathbb{Z} \times n\mathbb{Z})$ to $Y$ is a map $h : X \to Y$ with $h(\sigma^{(mi, nj)}(y)) = \sigma^{(i,j)}(h(y))$ for all $y \in X$ and $(i, j) \in \mathbb{Z}^2$, such that $h(y)_{(0,0)}$ depends only on the restriction of $y$ to a fixed finite set $N \subseteq \mathbb{Z}^2$. A block map $\chi$ from $Y$ to $(X, m\mathbb{Z} \times n\mathbb{Z})$ is a map $\chi : Y \to X$ with $\chi(\sigma^{(i,j)}(y)) = \sigma^{(mi, nj)}(\chi(y))$ for all $y \in Y$ and $(i, j)$, such that the restriction of $\chi(y)$ to $[0, m-1] \times [0, n-1]$ depends only on the restriction of $y$ to a fixed finite set. The system $(X, m\mathbb{Z} \times n\mathbb{Z})$ *admits $Y$ as a split factor* if there are block maps $h$ from $(X, m\mathbb{Z} \times n\mathbb{Z})$ to $Y$ and $\chi$ from $Y$ to $(X, m\mathbb{Z} \times n\mathbb{Z})$ with $h(\chi(y)) = y$ for every $y \in Y$; then $h$ maps $X$ onto $Y$ and $\chi$ is a *section* of $h$.

**Theorem (Salo and Törmä).** There is an algorithm that, given a subshift of finite type $Y \subseteq B^{\mathbb{Z}^2}$ by its finite alphabet $B$ and finite set of forbidden patterns, computes positive integers $m, n$ and an $m \times n$-periodic configuration $x \in \{0,1\}^{\mathbb{Z}^2}$ such that $(g^{-1}(x), m\mathbb{Z} \times n\mathbb{Z})$ admits $Y$ as a split factor, where $g^{-1}(x) = \{y \in \{0,1\}^{\mathbb{Z}^2} : g(y) = x\}$.

In particular $x$ has a $g$-preimage exactly when $Y$ is nonempty (proof of Theorem 8 of the source).

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](cellular-automata-on-z-d.md)
- [Finite, periodic and Garden-of-Eden configurations](finite-periodic-and-garden-of-eden-configurations.md)
- [Subshifts of finite type, sofic and effective subshifts](../../undecidable-problems/wang-tiles/aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)

## Proof depends on

- The semiweak universality of the Game of Life as a block map and the effective computation of its simulations (Theorems 1, 3 and 4 and Lemma 3 of the source).

## Expansion

A complete expansion states, from Sections 5, 7 and 8 of the source ("Composite gadgets and abstract circuits", "Universality" and "Corollaries"): the circuit system, the projection $f : Z_T \to T^{\mathbb{Z}^2}$ from the subshift $Z_T$ of circuits on gate tiles with satisfying signal assignments, whose image $Y_T$ is the set of satisfiable circuits among the well-formed circuits $X_T$; Theorem 1, a substitution $\tau : T \to \{0,1\}^{450 \times 450}$ such that, for $x \in X_T$, $\tau(x)$ has a $g$-preimage exactly when $x \in Y_T$; the blockings, partial block maps and weak, semiweak and strong simulations of Definitions 1–5; Theorem 3, that the circuit system is effectively strongly universal; Lemma 3, that a weakly, semiweakly or strongly universal block map on a full shift is effectively so; and Theorem 4, that the Game of Life is semiweakly universal as a block map. The theorem then follows by applying an effective semiweak simulation by $g$ to the block map from $Y$ to the one-point subshift $\{0\}^{\mathbb{Z}^2}$ and taking $x = \tau(0^{\mathbb{Z}^2})$ (proof of Theorem 7).

## Remarks

The source checks the properties of its gadgets with SAT solvers: "The results are conditional to SAT-solvers' claims about the gadgets being correct. We have not been able to verify any but the most obvious claims with straightforward search algorithms." (Section 1); Section 9 describes how the gadgets were found and verified.

## Sources

- V. Salo and I. Törmä, "Structure and computability of preimages in the Game of Life", *Theoretical Computer Science* 1042, 2025, article 115237, doi:10.1016/j.tcs.2025.115237; read in arXiv:2308.10198v2: the section "Definitions" (subshifts, block maps, sections and substitutions), Section 1 (the reliance on SAT solvers), Section 5 ("Composite gadgets and abstract circuits": the circuit system and Theorem 1), Section 7 ("Universality": Definitions 1–5, Theorem 3, Lemma 3 and Theorem 4), and Theorem 7 of Section 8 ("Corollaries") with its proof, and the proof of Theorem 8.
