# The dual of the Selmer kernel sequence

Let $K$ be a number field, $A$ an abelian variety over $K$ with dual $A^\vee$, and $m\ge 1$ an integer. Let $S$ be a finite set of places containing all archimedean places, all places of bad reduction of $A$, and all places above primes dividing $m$. Let $K_S$ be the maximal extension in a fixed algebraic closure $\bar K$ unramified outside $S$, and put $G_S=\operatorname{Gal}(K_S/K)$. For $B=A,A^\vee$ write $B_m=B[m](\bar K)$, viewed as a $G_S$-module. Write $H^i(K_v,-)$ for continuous Galois cohomology at finite places and Tate cohomology at archimedean places, using points over an algebraic closure of $K_v$ as coefficients for an abelian variety. Set $X=H^1(G_S,A^\vee_m)$, $P_B=\bigoplus_{v\in S}H^1(K_v,B_m)$, and $D=\bigoplus_{v\in S}H^1(K_v,A^\vee)$. Let $\beta:X\to P_{A^\vee}$ be localization and $p:P_{A^\vee}\to D$ the map induced by the local inclusions of torsion points. Thus $T=\ker(p\circ\beta)$ is $S_S(K,A^\vee)_m$.

For a discrete torsion group $E$, write $E^*=\operatorname{Hom}(E,\mathbb Q/\mathbb Z)$ with the topology of pointwise convergence into discrete $\mathbb Q/\mathbb Z$. For a homomorphism $f$ of such groups, $f^*$ pulls characters back along $f$.

**Theorem.** The groups $X$, $T$, $P_A$, and $P_{A^\vee}$ are finite, and $D$ is torsion. Endow all five groups with the discrete topology. The local abelian-variety pairings induce an isomorphism of compact groups $\Phi_D:\prod_{v\in S}H^0(K_v,A)\to D^*$, using the local field topology on $A(K_v)$ at finite places and the finite discrete Tate group at archimedean places. The sum of the local cup-product pairings through the Cartier pairings and local invariant maps induces an isomorphism of finite groups $\Phi_P:P_A\to P_{A^\vee}^*$. The sequence of continuous homomorphisms of compact groups

$$\prod_{v\in S}H^0(K_v,A)\xrightarrow{\ \beta^*\circ p^*\circ\Phi_D\ }X^*\xrightarrow{\ \mathrm{res}_T\ }T^*\longrightarrow 0$$

is exact, where $\mathrm{res}_T$ restricts a character to $T$. Its first arrow factors as $\gamma^1\circ\Phi_P^{-1}\circ p^*\circ\Phi_D$, with $\gamma^1=\beta^*\circ\Phi_P:P_A\to X^*$.

## Depends on

- [The Shafarevich–Tate and Selmer groups of an abelian variety](../selmer-and-shafarevich-tate-groups/selmer-and-shafarevich-tate-groups.md)
- [The reduction lemma for isogenies over the ring of S-integers](../selmer-and-shafarevich-tate-groups/reduction-lemma-for-isogenies.md)
- [Dual abelian variety](../../../../AlgebraicGeometry/abelian-varieties/rigidity-line-bundles-and-duality/dual-abelian-variety.md)
- [Dual abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/dual-abelian-scheme.md)
- [Tate cohomology groups of a finite group](../../../../RepresentationTheory/group-cohomology/tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md)
- [Cup products for profinite groups](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cup-products.md)
- [Local class field theory: cohomology and the existence theorem](../../../p-adic-numbers/class-field-theory-of-local-fields/local-class-field-theory-cohomology.md)
- [Tate local duality for abelian varieties](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-local-fields/tate-local-duality-for-abelian-varieties.md)

## Proof depends on

- [Poitou–Tate exact sequence](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/poitou-tate-exact-sequence.md)
- [Local Tate duality](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-local-fields/local-tate-duality.md)
- [Tate duality for the real numbers](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-local-fields/tate-duality-for-the-real-numbers.md)

## Sources

- J. S. Milne, Arithmetic Duality Theorems, 2nd ed., BookSurge (2006), ISBN 1-4196-4274-X, https://www.jmilne.org/math/Books/ADTnot.pdf, Chapter I, Lemma 6.15, pp. 86–87, dual diagram in the proof.
- J. S. Milne, Arithmetic Duality Theorems, 2nd ed., BookSurge (2006), ISBN 1-4196-4274-X, https://www.jmilne.org/math/Books/ADTnot.pdf, Chapter I, §4, pp. 55–56, local groups and their duality; Corollary 4.15, global finiteness; Corollary 3.4, p. 43, and Remark 3.7, p. 46, local duality for abelian varieties.
