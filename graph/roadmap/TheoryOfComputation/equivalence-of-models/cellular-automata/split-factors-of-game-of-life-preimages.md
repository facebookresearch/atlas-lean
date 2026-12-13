# Every subshift of finite type is a split factor of the preimages of a periodic Game of Life configuration

From a two-dimensional subshift of finite type $Y$ one can compute a periodic configuration $x$ of the Game of Life such that the set of preimages of $x$, acted on by the translations of the period lattice, factors onto $Y$ by a block map that has a block-map section.

Let $g : \{0,1\}^{\mathbb{Z}^2} \to \{0,1\}^{\mathbb{Z}^2}$ be the global map of the Game of Life, the two-dimensional [cellular automaton](cellular-automata-on-z-d.md) with the Moore neighborhood in which a live cell survives with two or three live neighbors and a dead cell becomes live with exactly three. For $\vec v \in \mathbb{Z}^2$ the shift $\sigma^{\vec v}$ acts on configurations by $\sigma^{\vec v}(z)_{\vec w} = z_{\vec w + \vec v}$. A [subshift of finite type](../../undecidable-problems/wang-tiles/aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md) $Y \subseteq C^{\mathbb{Z}^2}$ over a finite alphabet $C$ is the set of configurations in which no pattern of a given finite set of finite patterns occurs; it is given to an algorithm by $C$ and that set, and it may be empty. For positive integers $m, n$, a configuration $x$ is *$m \times n$-periodic* if $\sigma^{(m,0)}(x) = \sigma^{(0,n)}(x) = x$, as for [periodic configurations](finite-periodic-and-garden-of-eden-configurations.md); it is given by its $m \times n$ period block.

Let $X \subseteq A^{\mathbb{Z}^2}$ be invariant under $\sigma^{(m,0)}$ and $\sigma^{(0,n)}$. Its *$(m, n)$-blocking* $(X, m\mathbb{Z} \times n\mathbb{Z})$ is $X$ with $(i, j) \in \mathbb{Z}^2$ acting by $\sigma^{(mi, nj)}$. Write $R = [0, m-1] \times [0, n-1]$.

- A *block map* $h : (X, m\mathbb{Z} \times n\mathbb{Z}) \to Y$ is given by a finite set $N \subset \mathbb{Z}^2$ and a local rule $F : A^N \to C$, as $h(z)_{(i,j)} = F(\sigma^{(mi, nj)}(z)|_N)$ for all $z \in X$ and $(i, j) \in \mathbb{Z}^2$; it maps $X$ into $Y$, and $h \circ \sigma^{(mi, nj)} = \sigma^{(i,j)} \circ h$.
- A *block map* $\chi : Y \to (X, m\mathbb{Z} \times n\mathbb{Z})$ is given by a finite set $N \subset \mathbb{Z}^2$ and a local rule $H : C^N \to A^R$, with $\sigma^{(mi, nj)}(\chi(y))|_R = H(\sigma^{(i,j)}(y)|_N)$ for all $y \in Y$ and $(i, j) \in \mathbb{Z}^2$; it maps $Y$ into $X$, and $\chi \circ \sigma^{(i,j)} = \sigma^{(mi, nj)} \circ \chi$.
- $Y$ is a *split factor* of $(X, m\mathbb{Z} \times n\mathbb{Z})$ if there are a surjective block map $h : (X, m\mathbb{Z} \times n\mathbb{Z}) \to Y$ and a block map $\chi : Y \to (X, m\mathbb{Z} \times n\mathbb{Z})$ with $h(\chi(y)) = y$ for every $y \in Y$; such a $\chi$ is a *section* of $h$.

**Theorem (Salo and Törmä).** There is an algorithm that, given a subshift of finite type $Y \subseteq C^{\mathbb{Z}^2}$, computes positive integers $m, n$, an $m \times n$-periodic configuration $x \in \{0,1\}^{\mathbb{Z}^2}$, and local rules for a surjective block map $h : (g^{-1}(x), m\mathbb{Z} \times n\mathbb{Z}) \to Y$ and for a section $\chi$ of $h$, so that $Y$ is a split factor of $(g^{-1}(x), m\mathbb{Z} \times n\mathbb{Z})$, where

$$
g^{-1}(x) = \{ z \in \{0,1\}^{\mathbb{Z}^2} : g(z) = x \}.
$$

The set $g^{-1}(x)$ is invariant under $\sigma^{(m,0)}$ and $\sigma^{(0,n)}$.

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](cellular-automata-on-z-d.md)
- [Finite, periodic and Garden-of-Eden configurations](finite-periodic-and-garden-of-eden-configurations.md)
- [Subshifts of finite type, sofic and effective subshifts](../../undecidable-problems/wang-tiles/aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)

## Proof depends on

None.

## Expansion

The set $g^{-1}(x)$ is invariant under the translations by the period lattice because $g$ commutes with the shifts. The theorem is the source's effective semiweak universality of the Game of Life, applied to the block map from $Y$ onto the one-point subshift $\{0\}^{\mathbb{Z}^2}$. A semiweak simulation of a block map $\phi : Y \to D^{\mathbb{Z}^2}$ by $g$ consists of $m, n$, an injective substitution $\tau : D \to \{0,1\}^{m \times n}$ and a surjective partial block map $h$ from the $(m, n)$-blocking of $\{0,1\}^{\mathbb{Z}^2}$ onto $Y$, whose domain is the set of $z$ with $g(z) \in \tau(D^{\mathbb{Z}^2})$ and on which $\tau(\phi(h(z))) = g(z)$, together with a block-map section of $h$. For the map onto $\{0\}^{\mathbb{Z}^2}$, $x = \tau(0^{\mathbb{Z}^2})$ is $m \times n$-periodic, the domain of $h$ is exactly $g^{-1}(x)$, and the section shows that $Y$ is a split factor.

A complete expansion adds pages for:

- the $(m, n)$-blocking of a subshift, partial functions, the alphabet co-restriction of a block map, and the weak, semiweak and strong simulations of one block map by another (Definitions 1 to 4 of the source);
- weak, semiweak and strong universality and their effective versions (Definition 5);
- the strong simulation of a block map composed with a conjugacy (Lemma 1), and the transitivity of the three simulations, with the composite computed from its parts (Lemma 2);
- the circuit system $(f, Z_T, T^{\mathbb{Z}^2})$ of the section "Composite gadgets and abstract circuits", the satisfying signal assignments over the twelve gate tiles, and its effective strong universality (Theorem 3);
- the lemma that a block map on a full shift that is weakly, semiweakly or strongly universal is so effectively (Lemma 3);
- the substitution of Theorem 1, a $450 \times 450$ Game of Life pattern for each gate tile such that a well-formed circuit's image has a $g$-preimage exactly when the circuit is satisfiable, built from the wires and gadgets of the sections "Wires" and "The basic gadgets" (a charger and splitter, signal shifting and inversion, a wire crossing, a universal logic gate and a constant charger);
- the semiweak universality of the Game of Life (Theorem 4), whose section fills each gate's macrotile with one fixed preimage for each tuple of wire signals.

The node [Whether a periodic configuration has a preimage under the Game of Life is Π⁰₁-complete](whether-a-periodic-configuration-has-a-preimage.md) rests on the same theorem.

## Remarks

The source's claims beyond the statement above. "Now $x$ has a $g$-preimage if and only if $Y$ is nonempty." (Section 8, proof of Theorem 8, p. 26.) "which is, again, valid assuming the verification script is correct." (Section 5, p. 18, of the substitution of Theorem 1.)

## Sources

- V. Salo and I. Törmä, "Structure and computability of preimages in the Game of Life", *Theoretical Computer Science* 1042, 2025, article 115237, doi:10.1016/j.tcs.2025.115237; read in arXiv:2308.10198v2: Theorem 7 of the section "Corollaries" with its proof; the definitions of the section "Definitions" (subshifts of finite type, block maps, sections and split block maps); Definitions 1 to 5, Lemmas 1 to 3 and Theorems 3 and 4 of the section "Universality"; Theorem 1 and the circuit system of the section "Composite gadgets and abstract circuits"; and the section "Implementation and verification of SAT-based searches".
