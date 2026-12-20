# The m-primary Shafarevich–Tate and Selmer groups do not depend on S

Let $K$, $A$, $S$, $G_S$ and $m$ be as in
[The Shafarevich–Tate and Selmer groups of an abelian variety](selmer-and-shafarevich-tate-groups.md): $S$ contains the
archimedean places and the places of bad reduction of $A$, and $m \ge 1$ is a unit in $R_{K,S}$. Then, for all such $S$ and
$m$,

$$\text{Ш}_S(K, A)(m) = \text{Ш}(K, A)(m), \qquad S_S(K, A, m) = S(K, A, m),$$

where the groups for $S$ are regarded inside those for the set of all places by inflation along $G_K \to G_S$, which is
injective on $H^1(G_S, A)(m)$ and on $H^1(G_S, A(m))$ by the inflation sequences.

Proof (Milne). Milne takes the kernel–cokernel sequence of
$H^1(K, A)(m) \to \bigoplus_{\text{all } v} H^1(K_v, A)(m) \to \bigoplus_{v \notin S} H^1(K_v, A)(m)$: by the inflation
sequences, the classes of $H^1(K, A)(m)$ with trivial localization outside $S$ are the image of $H^1(G_S, A)(m)$, on which
inflation is injective, so the classes with trivial localization at every place are the image of $\text{Ш}_S(K, A)(m)$; the
same argument with $H^1(K, A(m))$ in place of $H^1(K, A)(m)$ gives the second equality.

## Depends on

- [The Shafarevich–Tate and Selmer groups of an abelian variety](selmer-and-shafarevich-tate-groups.md)
- [Inflation, restriction and conjugation](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/inflation-restriction-and-conjugation.md), for inflation

## Proof depends on

- [The inflation sequences for restricted ramification](inflation-sequences-for-restricted-ramification.md)

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, Corollary 6.6 and its proof, pp. 76–77 ("For all $S$ and $m$ (as in the first paragraph),
  $\text{Ш}_S(K, A)(m) = \text{Ш}(K, A)(m)$, $S_S(K, A, m) = S(K, A, m)$", p. 76; the proof, p. 77: "This sequence identifies
  $\text{Ш}(K, A)(m)$ with $\text{Ш}_S(K, A)(m)$. The second equality is proved by replacing $H^1(K, A)(m)$ in the proof with
  $H^1(K, A(m))$").
