# The Shafarevich–Tate and Selmer groups of an abelian variety

Let $K$ be a number field with algebraic closure $\bar K$, $G_K = \operatorname{Gal}(\bar K/K)$, and $A$ an
[abelian variety](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over $K$. Let $S$ be a
nonempty set of places of $K$ containing the archimedean places and the places at which $A$ has bad reduction, $K_S \subseteq \bar K$
the maximal extension of $K$ unramified outside $S$, $G_S = \operatorname{Gal}(K_S/K)$, and
$R_{K,S} = \bigcap_{v \notin S} \mathcal{O}_v$ the ring of $S$-integers. Let $m \ge 1$ be an integer that is a unit in $R_{K,S}$;
when $S$ is the set of all places, $K_S = \bar K$, $G_S = G_K$, $R_{K,S} = K$ and $m$ is any integer $\ge 1$. Write
$A_m = A[m](\bar K)$, the points of order dividing $m$ (the kernel of multiplication by $m$, an
[isogeny](../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md)), which lie in $A(K_S)$ by the
[reduction lemma](reduction-lemma-for-isogenies.md), so that $G_S$ acts on $A_m$ and on each $A_{m^n}$; and for an abelian group $M$
let $M(m)$ be its $m$-primary part, the elements killed by a power of $m$, and $A(m) = \bigcup_n A_{m^n}$.

For each place $v$ fix a $K$-embedding $\bar K \to \bar K_v$, which identifies $G_v = \operatorname{Gal}(\bar K_v/K_v)$ with
a decomposition group in $G_K$, as in
[Galois groups with restricted ramification and their modules](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-local-and-global-fields/galois-cohomology-of-number-fields/galois-groups-with-restricted-ramification.md).
For an algebraic group $X$ over $K$ write $H^r(G_S, X) = H^r(G_S, X(K_S))$ and $H^r(K, X) = H^r(G_K, X(\bar K))$, and for
an algebraic group $X$ over $K_v$ write $H^r(K_v, X) = H^r(G_v, X(\bar K_v))$, with the Tate cohomology group
$\hat H^r(G_v, X(\bar K_v))$ in its place when $v$ is archimedean; $H^r(\cdot, A(m))$ is $\varinjlim_n H^r(\cdot, A_{m^n})$. The
**localization** at $v$ is restriction to $G_v$, through $G_v \to G_K \to G_S$, followed by the map induced by
$A(K_S) \subseteq A(\bar K_v)$, or by $A_m \subseteq A(\bar K_v)$ on $H^1(\cdot, A_m)$.

1. The **Shafarevich–Tate group** relative to $S$ is

    $$\text{Ш}_S(K, A) = \ker\Bigl(H^1(G_S, A) \to \prod_{v \in S} H^1(K_v, A)\Bigr).$$

2. The **Selmer groups** relative to $S$ are

    $$S_S(K, A)_m = \ker\Bigl(H^1(G_S, A_m) \to \prod_{v \in S} H^1(K_v, A)\Bigr), \qquad S_S(K, A, m) = \ker\Bigl(H^1(G_S, A(m)) \to \prod_{v \in S} H^1(K_v, A)\Bigr),$$

    and $S_S(K, A, m) = \varinjlim_n S_S(K, A)_{m^n}$.

3. When $S$ is the set of all places, $S$ is dropped from the notation: the **Shafarevich–Tate group** of $A$ is

    $$\text{Ш}(K, A) = \ker\Bigl(H^1(K, A) \to \prod_{\text{all } v} H^1(K_v, A)\Bigr),$$

    and for an integer $m \ge 1$ the **$m$-Selmer group** is $S^{(m)}(K, A) = S(K, A)_m = \ker\bigl(H^1(K, A_m) \to \prod_{\text{all } v} H^1(K_v, A)\bigr)$,
    with $S(K, A, m) = \ker\bigl(H^1(K, A(m)) \to \prod_{\text{all } v} H^1(K_v, A)\bigr)$.

Milne writes the target of the localization as a direct sum; a class has trivial localization at all but finitely many
places ([local triviality almost everywhere](local-triviality-almost-everywhere.md)), and the kernels are the same.

## Depends on

- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over $K$ and $K_v$
- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for good and bad reduction at a place
- [Isogenies of abelian schemes](../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md), for multiplication by $m$ and its kernel $A[m]$
- [Galois groups with restricted ramification and their modules](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-local-and-global-fields/galois-cohomology-of-number-fields/galois-groups-with-restricted-ramification.md), for $K_S$, $G_S$ and the decomposition groups
- [The reduction lemma for isogenies over the ring of S-integers](reduction-lemma-for-isogenies.md), for $A_m \subseteq A(K_S)$ and $A_{m^n} \subseteq A(K_S)$, through which $G_S$ acts on $A_m$ and on $A_{m^n}$
- [Cohomology of a profinite group with discrete coefficients](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-with-discrete-coefficients.md), for the cohomology groups and restriction
- [Tate cohomology groups of a finite group](../../../../RepresentationTheory/group-cohomology/tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md), for the groups at the archimedean places

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, §6, pp. 72–73 (the conventions of the section: $S$, $K_S$, $G_S$, $R_{K,S}$, $m$ a unit in $R_{K,S}$, the
  fixed embeddings $K^s \to K_v^s$, $H^r(G_S, X)$, $H^r(K_v, X)$ with Tate cohomology at the archimedean primes, and
  $H^r(\cdot, X(m)) = \varinjlim H^r(\cdot, X_{m^n})$), Lemma 6.1, p. 73 (the points of $A_m$ have their coordinates in $K_S$), and pp. 74–75 (the definitions of $\text{Ш}_S(K, A)$, $S_S(K, A)_m$
  and $S_S(K, A, m)$, $S_S(K, A, m) = \varinjlim S_S(K, A)_{m^n}$, and $\text{Ш}(K, A)$ and $S(K, A, m)$ when $S$ contains all
  primes). Milne works over a global field; this page takes $K$ a number field.
