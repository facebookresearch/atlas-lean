# Sen's operator vanishes exactly when inertia acts through a finite quotient

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field $k$ is perfect of characteristic $p$, $C$ the completion of $\bar K$, $V$ a $p$-adic representation of $G_K$ with $\rho \colon G_K \to \operatorname{Aut}_{\mathbb{Q}_p}(V)$, $I_K$ the inertia subgroup, and $\Theta$ the Sen operator of $C \otimes_{\mathbb{Q}_p} V$. If $k$ is algebraically closed, then $\Theta = 0$ if and only if $\rho(G_K)$ is finite. In general, $\Theta = 0$ if and only if $\rho(I_K)$ is finite.

## Depends on

- [Sen's operator of a C-representation](sen-operator.md), for $\Theta$ and the choice of a totally ramified $\mathbb{Z}_p$-extension $K_\infty/K$
- [Maximal unramified subextension](../../../../../discriminants-ramification/maximal-unramified-subextension/maximal-unramified-subextension.md), for $K^{\mathrm{ur}} \subseteq \bar K$ in the definition $I_K = \operatorname{Gal}(\bar K/K^{\mathrm{ur}})$

## Proof depends on

- [Kernel of Sen's operator and C-admissibility](kernel-of-the-sen-operator.md), for the criterion $\Theta = 0$ in terms of a $C$-basis of $G_K$-invariant vectors
- [Sen's theorem on the Lie algebra of the image](sen-lie-algebra-theorem.md), for the minimal subspace description of $\operatorname{Lie}(\rho(G_K))$ in terms of the cyclotomic Sen operator when $k$ is algebraically closed
- [Completion of the maximal unramified extension](ramification-estimates-for-z-p-extensions/completed-unramified-base-change/completion-of-the-maximal-unramified-extension.md), for the complete discretely valued field $K' = \widehat{K^{\mathrm{ur}}}$ with residue field $\bar k$
- [The Ax–Sen–Tate theorem for a closed subgroup](../../../galois-invariants-of-the-p-adic-complex-numbers/forall-mem-map-eq-iff-mem-closure-fixed-2.md), for $C^{I_K} = K'$
- [Linear disjointness from the maximal unramified extension](ramification-estimates-for-z-p-extensions/completed-unramified-base-change/linear-disjointness-from-the-maximal-unramified-extension.md), for the restriction isomorphism $\operatorname{Gal}(K_n K^{\mathrm{ur}}/K^{\mathrm{ur}}) \cong \operatorname{Gal}(K_n/K)$ at each finite layer $K_n$ of $K_\infty/K$
- [Sen's almost étale descent and decompletion](sen-decompletion.md), for the description of the decompleted space by $K$-finite vectors and its basis over $K_\infty$
- [Sen's operator of a C-representation](sen-operator.md), for the local exponential characterization (4.17) of $\Theta$
- [Sen's operator as the derivative of the Γ-action](sen-operator-as-a-derivative.md), for the derivative formula (4.18) on decompleted vectors

## Expansion

The remaining proof prerequisites are:

- The equivalence, for a compact $p$-adic Lie group, of zero Lie algebra, openness of the trivial subgroup and finiteness.
- The restriction isomorphism $G_{K'} \cong I_K$ with common completed algebraic closure $C$.
- Equality of the Sen operators before and after restriction to $I_K$, for $K_\infty/K$ and $K'K_\infty/K'$ with topological generators corresponding under restriction.

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by S. Sen, Invent. Math. 62 (1980), 89–116 (locator to be checked).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §4.3.5, Proposition 4.43, p. 105 ("a result of Sen whose proof will be given in the next section"), with Proposition 4.44 and Corollary 4.45, p. 105; §4.4, p. 107 ("The main objective of this section is to show Proposition 4.43."), and the proof of Proposition 4.43 from Theorem 4.47, p. 110; preface ("(b) Theorem 4.47. Actually only its corollary, Proposition 4.43, is needed.").
