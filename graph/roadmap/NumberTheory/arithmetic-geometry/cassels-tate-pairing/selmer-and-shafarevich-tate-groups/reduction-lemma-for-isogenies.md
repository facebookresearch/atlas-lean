# The reduction lemma for isogenies over the ring of S-integers

Let $K$ be a number field with algebraic closure $\bar K$, and $S$ a set of places of $K$ containing the archimedean places;
let $K_S \subseteq \bar K$ be the maximal extension of $K$ unramified outside $S$, $G_S = \operatorname{Gal}(K_S/K)$, and
$R_{K,S} = \bigcap_{v \notin S} \mathcal{O}_v$ the ring of $S$-integers, as in
[Galois groups with restricted ramification and their modules](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-local-and-global-fields/galois-cohomology-of-number-fields/galois-groups-with-restricted-ramification.md).
For an algebraic group $X$ over $K$ write $H^r(G_S, X) = H^r(G_S, X(K_S))$. Let $A$ and $B$ be
[abelian varieties](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over $K$ with good reduction
outside $S$, and let $f \colon A \to B$ be an
[isogeny](../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md) whose degree is a unit in $R_{K,S}$,
with kernel $A_f = \operatorname{Ker}(f)$. Then all points of $A_f(\bar K)$ have their coordinates in $K_S$, and the sequence

$$0 \to A_f(K_S) \to A(K_S) \xrightarrow{\ f\ } B(K_S) \to 0$$

is exact. In particular, for every integer $m \ge 1$ that is a unit in $R_{K,S}$, the group $A_m = A[m](\bar K)$ of points of
order dividing $m$ lies in $A(K_S)$ and the **Kummer sequence**

$$0 \to A_m \to A(K_S) \xrightarrow{\ m\ } A(K_S) \to 0$$

is exact, which gives the exact cohomology sequence
$\cdots \to H^r(G_S, A_m) \to H^r(G_S, A) \xrightarrow{\ m\ } H^r(G_S, A) \to H^{r+1}(G_S, A_m) \to \cdots$. When $S$ is the set of
all places, $K_S = \bar K$ and this is the Kummer sequence $0 \to A_m \to A(\bar K) \xrightarrow{m} A(\bar K) \to 0$ for every
$m \ge 1$.

Proof (Milne). Let $P \in B(K)$; its inverse image $f^{-1}(P)$ is a finite subscheme of $A$, and it suffices to show that it
splits over $K_S$: then $P$ is in the image of $A(K_S) \to B(K_S)$, and for $P = 0$ this says that $A_f(K_S) = A_f(\bar K)$; a
point of $B(K_S)$ is a point of $B(K')$ for a finite extension $K'$ of $K$ in $K_S$, to which the same argument applies. By
assumption, $A$ and $B$ extend to abelian schemes $\mathcal{A}$ and $\mathcal{B}$ over $\operatorname{Spec} R_{K,S}$. The map $f$ extends
to a finite flat map $\mathcal{A} \to \mathcal{B}$, which is étale because its degree is prime to the residue characteristics of
$R_{K,S}$. The point $P$ extends to a section of $\mathcal{B}$ over $\operatorname{Spec} R_{K,S}$, whose inverse image is a finite étale
subscheme of $\mathcal{A}$ over $\operatorname{Spec} R_{K,S}$, and any such scheme splits over $K_S$.

## Depends on

- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over $K$
- [Galois groups with restricted ramification and their modules](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-local-and-global-fields/galois-cohomology-of-number-fields/galois-groups-with-restricted-ramification.md), for $S$, $K_S$, $G_S$ and $R_{K,S}$
- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for good reduction outside $S$
- [Isogenies of abelian schemes](../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md), for isogenies, their degrees and their kernels
- [The long exact cohomology sequence](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/long-exact-cohomology-sequence.md), for the cohomology sequence

## Proof depends on

- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for the abelian schemes over $R_{K,S}$ extending $A$ and $B$ and the extension of $f$ and of $P$
- [Isogenies of abelian schemes](../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md), for the finite flat extension of $f$ (its item 1); its item 2 gives the étaleness of multiplication by an integer invertible on the base, and Milne's proof of Lemma I.6.1 gives the étaleness of a general $f$ whose degree is prime to the residue characteristics
- [Galois groups with restricted ramification and their modules](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-local-and-global-fields/galois-cohomology-of-number-fields/galois-groups-with-restricted-ramification.md), for $K_S$, over whose ring of integers the finite étale schemes over $R_{K,S}$ split

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, the conventions of §6, pp. 72–73 ($K_S$, $G_S$, $R_{K,S}$ and $H^r(G_S, X) = H^r(G_S, X(K_S))$), Lemma 6.1 and its
  proof, p. 73, and the exact cohomology sequences after it, p. 74.
