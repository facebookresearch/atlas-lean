# The action of the quotient on the cohomology of a normal subgroup

Let $G$ be a profinite group, $H$ a closed normal subgroup and $A$ a discrete $G$-module. For $\sigma \in G$ the
[conjugation](inflation-restriction-and-conjugation.md) $\sigma_* \colon H^n(H, A) \to H^n(H, A)$ (here
$\sigma H \sigma^{-1} = H$ and $\sigma A = A$) makes the [cohomology](../cohomology-with-discrete-coefficients.md)
group $H^n(H, A)$, $n \ge 0$, a discrete $G$-module. Then $H$ acts trivially on $H^n(H, A)$, so that $H^n(H, A)$ is a
discrete $G/H$-module; in particular the conjugation $\sigma_* \colon H^n(G, A) \to H^n(G, A)$ is the identity for
every $\sigma \in G$.

## Depends on

- [Inflation, restriction and conjugation](inflation-restriction-and-conjugation.md), for $\sigma_*$

## Proof depends on

- [Induced modules are cohomologically trivial](../induced-modules-and-shapiro-s-lemma/induced-modules-are-cohomologically-trivial.md), for $H^n(H, \operatorname{Ind}_G(A)) = 0$ in the dimension shifting
- [Functoriality and the connecting homomorphisms](functoriality-and-connecting-homomorphisms.md), for
  $\delta \circ \sigma_* = \sigma_* \circ \delta$, along which the statement shifts from $H^0(H, A) = A^H$, where it
  is clear, to all $n$
- [The long exact cohomology sequence](../long-exact-cohomology-sequence.md) and
  [Induced modules are acyclic](../induced-modules-and-shapiro-s-lemma/induced-modules-are-acyclic.md), for the dimension shifting

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter I, §6, the action by conjugation before
  Proposition (1.6.3), and Proposition (1.6.3) with its proof, p. 61:

  > Now let $H$ be a closed normal subgroup of $G$. If $A$ is a discrete $G$-module, then the cohomology group
  > $H^n(H, A)$ is a discrete $G$-module, too: each $\sigma \in G$ acts on it by conjugation $\sigma_*$.
  >
  > (1.6.3) Proposition. The closed normal subgroup $H$ acts trivially on the cohomology group $H^n(H, A)$, i.e.
  > $H^n(H, A)$ is a $G/H$-module. In particular, the conjugation $\sigma_* \colon H^n(G, A) \to H^n(G, A)$ is the
  > identity for all $\sigma \in G$.

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>:
  Chapter II, Example 1.27(d) and Remark 1.28(b), p. 69, for finite groups.
