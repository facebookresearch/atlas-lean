# The inflation sequences for restricted ramification

Let $K$, $A$, $S$, $G_S$, $m$ and $A(m)$ be as in
[The Shafarevich–Tate and Selmer groups of an abelian variety](selmer-and-shafarevich-tate-groups.md): $S$ contains the
archimedean places and the places of bad reduction of $A$, and $m \ge 1$ is a unit in $R_{K,S}$. Then inflation along
$G_K \to G_S$ and localization at the places outside $S$ give exact sequences

$$0 \to H^1(G_S, A(m)) \to H^1(K, A(m)) \to \prod_{v \notin S} H^1(K_v, A),$$

$$0 \to H^1(G_S, A)(m) \to H^1(K, A)(m) \to \prod_{v \notin S} H^1(K_v, A).$$

Proof (Milne). For $v \notin S$, the localization of the image of $H^1(G_S, A(m))$ factors through
$H^1(G_v/I_v, A(K_v^{\mathrm{un}}))$, which is zero, so that image lies in the kernel. Conversely, let $a$ lie in the kernel;
after replacing $m$ by a power, $a$ is the image of some $b \in H^1(K, A_m)$, and it suffices to show that $b$ is split by a
finite extension of $K$ unramified outside $S$. After such an extension, $A[m](K) = A_m$, by the
reduction lemma, and $b$ is a homomorphism $f \colon G_K \to A_m$; the fixed field $K_f$ of $\ker(f)$ is unramified outside $S$,
as can be checked locally: for
$v \notin S$ the image of $b$ in $H^1(K_v, A_m)$ comes from some $c_v \in A(K_v)$, and the closure of $K_f$ in $\bar K_v$ is
$K_v(m^{-1}c_v)$, which is unramified. Injectivity is that of inflation on $H^1$. The second sequence follows from the first by the
snake lemma, through the Kummer sequences $\varinjlim_n A(K)/m^nA(K) \to H^1(\cdot, A(m)) \to H^1(\cdot, A)(m) \to 0$.

## Depends on

- [The Shafarevich–Tate and Selmer groups of an abelian variety](selmer-and-shafarevich-tate-groups.md), for $G_S$, $A(m)$ and the localization maps
- [Inflation, restriction and conjugation](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/inflation-restriction-and-conjugation.md), for inflation

## Proof depends on

- [Places of good reduction](places-of-good-reduction.md), for $H^1(G_v/I_v, A(K_v^{\mathrm{un}})) = 0$ at $v \notin S$ (its statement) and the unramified extensions $K_v(m^{-1}c_v)$ (clause 2 of the local form of the reduction lemma that the node covers)
- [The reduction lemma for isogenies over the ring of S-integers](reduction-lemma-for-isogenies.md), for $A_m \subseteq A(K_S)$ and the Kummer sequences
- [The five term exact sequence](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/five-term-exact-sequence.md), for the injectivity of inflation on $H^1$
- [Cohomology commutes with direct limits](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-commutes-with-direct-limits.md), for $H^1(\cdot, A(m)) = \varinjlim_n H^1(\cdot, A_{m^n})$

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, Proposition 6.5 and its proof, pp. 75–76 (Milne writes the targets as direct sums over $v \notin S$; the
  proof uses Proposition 3.8 and Lemma 6.1).
