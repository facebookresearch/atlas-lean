# The five term exact sequence

Let $G$ be a profinite group, $H$ a closed normal subgroup and $A$ a discrete $G$-module. With the
[inflation and restriction](change-of-group/inflation-restriction-and-conjugation.md) maps and the
[transgression](change-of-group/transgression.md), the sequence

$$
0 \to H^1(G/H, A^H) \xrightarrow{\inf} H^1(G, A) \xrightarrow{\operatorname{res}} H^1(H, A)^{G/H}
\xrightarrow{\operatorname{tg}} H^2(G/H, A^H) \xrightarrow{\inf} H^2(G, A)
$$

of [cohomology](cohomology-with-discrete-coefficients.md) groups is exact. Moreover, if $n \ge 1$ and
$H^i(H, A) = 0$ for $i = 1, \dots, n - 1$, the sequence

$$
0 \to H^n(G/H, A^H) \xrightarrow{\inf} H^n(G, A) \xrightarrow{\operatorname{res}} H^n(H, A)^{G/H}
\xrightarrow{\operatorname{tg}} H^{n+1}(G/H, A^H) \xrightarrow{\inf} H^{n+1}(G, A)
$$

is exact. In particular inflation followed by restriction is exact at $H^n(G, A)$ in these cases.

Here, for $n \ge 2$, the transgression $\operatorname{tg} \colon H^n(H, A)^{G/H} \to H^{n+1}(G/H, A^H)$ is defined by
induction on $n$, starting from the [transgression](change-of-group/transgression.md) in degree one. Let
$\bar A = \operatorname{Ind}_G(A)$ and $A_1 = \bar A / A$, so that $0 \to A \to \bar A \to A_1 \to 0$ is exact, and
$0 \to A^H \to \bar A^H \to A_1^H \to 0$ is exact since $H^1(H, A) = 0$. As $\bar A$ is induced as a $G$-module and
as an $H$-module and $\bar A^H$ is an induced $G/H$-module, the connecting homomorphisms

$$
\delta \colon H^{n-1}(H, A_1) \xrightarrow{\ \sim\ } H^n(H, A), \qquad
\delta \colon H^n(G/H, A_1^H) \xrightarrow{\ \sim\ } H^{n+1}(G/H, A^H)
$$

are isomorphisms, the first compatible with the action of $G/H$, and $H^i(H, A_1) \cong H^{i+1}(H, A) = 0$ for
$i = 1, \dots, n - 2$. The transgression of $A$ in degree $n$ is
$\operatorname{tg} = \delta \circ \operatorname{tg}_{A_1} \circ \delta^{-1}$, where
$\operatorname{tg}_{A_1} \colon H^{n-1}(H, A_1)^{G/H} \to H^n(G/H, A_1^H)$ is the transgression of $A_1$ in degree
$n - 1$.

For abstract groups and representations, Mathlib has the degree-one case, the exactness of the short complex
`groupCohomology.H1InfRes A S` of inflation and restriction for a normal subgroup `S`
(`groupCohomology.H1InfRes_exact`).

## Depends on

- [Inflation, restriction and conjugation](change-of-group/inflation-restriction-and-conjugation.md), for $\inf$
  and $\operatorname{res}$
- [The action of the quotient on the cohomology of a normal subgroup](change-of-group/action-of-the-quotient-on-the-cohomology-of-a-normal-subgroup.md),
  for the action of $G/H$ on $H^n(H, A)$
- [The transgression](change-of-group/transgression.md), for $\operatorname{tg}$ in degree one, which the statement
  extends to degree $n$
- [Induced modules are acyclic](induced-modules-and-shapiro-s-lemma/induced-modules-are-acyclic.md), for $\operatorname{Ind}_G(A)$ in the definition of
  $\operatorname{tg}$ in degree $n$
- [The long exact cohomology sequence](long-exact-cohomology-sequence.md), for the connecting homomorphisms
  $\delta$ in that definition
- [Induced modules are cohomologically trivial](induced-modules-and-shapiro-s-lemma/induced-modules-are-cohomologically-trivial.md), for
  $\operatorname{Ind}_G(A)$ induced as an $H$-module and $\operatorname{Ind}_G(A)^H$ as a $G/H$-module, which make
  those $\delta$ isomorphisms
- [Cohomology of a profinite group with discrete coefficients](cohomology-with-discrete-coefficients.md), for
  the cohomology groups

## Proof depends on

- [Induced modules are cohomologically trivial](induced-modules-and-shapiro-s-lemma/induced-modules-are-cohomologically-trivial.md), for $H^i(H, \operatorname{Ind}_G(A)) = 0$ and the induced $G/H$-module $\operatorname{Ind}_G(A)^H$ in the induction on $n$
- [The transgression](change-of-group/transgression.md), for the cochain description of the transgression
  (Proposition (1.6.6)) used in the proof
- [The action of the quotient on the cohomology of a normal subgroup](change-of-group/action-of-the-quotient-on-the-cohomology-of-a-normal-subgroup.md),
  for $H^1(G, A)^G = H^1(G, A)$, so that restriction lands in the $G/H$-invariants
- [Functoriality and the connecting homomorphisms](change-of-group/functoriality-and-connecting-homomorphisms.md),
  [the long exact cohomology sequence](long-exact-cohomology-sequence.md) and
  [Induced modules are acyclic](induced-modules-and-shapiro-s-lemma/induced-modules-are-acyclic.md), for the induction on $n$ by dimension shifting
  along $0 \to A \to \operatorname{Ind}_G(A) \to A_1 \to 0$, which defines $\operatorname{tg}$ in degree $n$

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter I, §6, Proposition (1.6.7) (Five Term
  Exact Sequence), p. 67, with its proof, pp. 67–68, whose induction defines $\operatorname{tg}$ in degree $n$:

  > (1.6.7) Proposition (Five Term Exact Sequence). Let $H$ be a closed normal subgroup of $G$ and let $A$ be a
  > $G$-module. We then have an exact sequence
  > $0 \longrightarrow H^1(G/H, A^H) \xrightarrow{\inf} H^1(G, A) \xrightarrow{\operatorname{res}} H^1(H, A)^{G/H} \xrightarrow{\operatorname{tg}} H^2(G/H, A^H) \xrightarrow{\inf} H^2(G, A)$.
  > Moreover, if $H^i(H, A) = 0$ for $i = 1, \dots, n - 1$, we have an exact sequence
  > $0 \longrightarrow H^n(G/H, A^H) \xrightarrow{\inf} H^n(G, A) \xrightarrow{\operatorname{res}} H^n(H, A)^{G/H} \xrightarrow{\operatorname{tg}} H^{n+1}(G/H, A^H) \xrightarrow{\inf} H^{n+1}(G, A)$.
  >
  > (from the proof, p. 68) Consider the sequence $0 \longrightarrow A^H \longrightarrow \bar A^H \longrightarrow A_1^H \longrightarrow 0$,
  > where $\bar A = \operatorname{Ind}_G(A)$, which is exact since $H^1(H, A) = 0$. … where the $\delta$'s are
  > isomorphisms, since $\bar A$ is $G$-induced and $H$-induced, and $\bar A^H$ is $G/H$-induced. The lower map
  > $\operatorname{tg}$ is defined by the upper one.

- R. Sharifi, *Group and Galois Cohomology*, lecture notes, <https://www.math.ucla.edu/~sharifi/groupcoh.pdf>:
  Proposition 2.2.18, for the inflation–restriction part.
