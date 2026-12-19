# The Selmer exact sequence

Let $K$, $A$, $S$, $G_S$ and $m$ be as in
[The Shafarevich–Tate and Selmer groups of an abelian variety](selmer-and-shafarevich-tate-groups.md): $S$ contains the
archimedean places and the places of bad reduction of $A$, and $m \ge 1$ is a unit in $R_{K,S}$. Then the sequence

$$0 \to A(K)/mA(K) \to S_S(K, A)_m \to \text{Ш}_S(K, A)[m] \to 0$$

is exact, where $A(K)/mA(K) \to H^1(G_S, A_m)$ is the connecting map of the Kummer sequence and
$S_S(K, A)_m \to \text{Ш}_S(K, A)$ the map induced by $A_m \subseteq A(K_S)$. When $S$ is the set of all places, this is the
exact sequence

$$0 \to A(K)/mA(K) \to S^{(m)}(K, A) \to \text{Ш}(K, A)[m] \to 0$$

for every integer $m \ge 1$.

Proof (Milne). The Kummer sequence $0 \to A_m \to A(K_S) \xrightarrow{m} A(K_S) \to 0$ of the
[reduction lemma](reduction-lemma-for-isogenies.md) gives the exact sequence
$0 \to A(K)/mA(K) \to H^1(G_S, A_m) \to H^1(G_S, A)[m] \to 0$. Apply the snake lemma to the map from it to the sequence
$0 \to \prod_{v \in S} H^1(K_v, A) = \prod_{v \in S} H^1(K_v, A) \to 0$ given by localization, which is zero on $A(K)/mA(K)$
because the image of a Kummer class in $H^1(K_v, A)$ vanishes.

## Depends on

- [The Shafarevich–Tate and Selmer groups of an abelian variety](selmer-and-shafarevich-tate-groups.md)
- [The reduction lemma for isogenies over the ring of S-integers](reduction-lemma-for-isogenies.md), for the Kummer sequence and its connecting map

## Proof depends on

- [The reduction lemma for isogenies over the ring of S-integers](reduction-lemma-for-isogenies.md), for the exactness of the Kummer sequence over $K_S$
- [The long exact cohomology sequence](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/long-exact-cohomology-sequence.md), for the cohomology sequence of the Kummer sequence

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, Proposition 6.4 and its proof, p. 75 ("There is an exact sequence
  $0 \to A(K)^{(m)} \to S_S(K, A)_m \to \text{Ш}_S(K, A)_m \to 0$"; "Apply the snake lemma to the diagram"), with the
  conventions of p. 75 when $S$ contains all primes.
