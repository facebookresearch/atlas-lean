# A class in H¹(K, A) is locally trivial at almost all places

Let $K$ be a number field, $A$ an
[abelian variety](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over $K$, and $H^1(K, A)$ and the
local groups $H^1(K_v, A)$ as in [The Shafarevich–Tate and Selmer groups of an abelian variety](selmer-and-shafarevich-tate-groups.md).
For every $a \in H^1(K, A)$, the image of $a$ in $H^1(K_v, A)$ is zero for all but finitely many places $v$ of $K$.

Proof (Milne). As $H^1(K, A)$ is torsion, $na = 0$ for some $n \ge 1$, and as $H^1(K, A_n) \to H^1(K, A)[n]$ is surjective, by
the Kummer sequence, $a$ is the image of some $b \in H^1(K, A_n)$. For almost all $v$, $A_n$ is an unramified $G_v$-module and
$b$ restricts to an unramified class at $v$. Therefore, for almost all $v$, the image of $a$ in $H^1(K_v, A)$ comes from
$H^1(G_v/I_v, A(K_v^{\mathrm{un}}))$, which is zero at the places of good reduction not above a prime dividing $n$, all but
finitely many.

## Depends on

- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md)
- [The Shafarevich–Tate and Selmer groups of an abelian variety](selmer-and-shafarevich-tate-groups.md), for $H^1(K, A)$ and the localization maps

## Proof depends on

- [Cohomology in positive degrees is torsion](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-in-positive-degrees-is-torsion.md), for $na = 0$
- [The reduction lemma for isogenies over the ring of S-integers](reduction-lemma-for-isogenies.md), for the Kummer sequence and for $A_n \subseteq A(K_S)$, unramified outside a finite $S$
- [Cohomology as a direct limit over finite quotients](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-as-a-direct-limit-over-finite-quotients.md), for $b$ inflated from a finite Galois extension, unramified at almost all places
- [Places of good reduction](places-of-good-reduction.md), for $H^1(G_v/I_v, A(K_v^{\mathrm{un}})) = 0$
- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for the finitely many places of bad reduction

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, Lemma 6.3 and its proof, p. 74 ("Let $a$ be an element of $H^1(K, A)$. Then for all but finitely many primes $v$
  of $K$, the image of $a$ in $H^1(K_v, A)$ is zero"; the proof uses Proposition 3.8).
