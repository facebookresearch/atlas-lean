# Gelbart–Jacquet symmetric-square functorial lift from GL₂ to GL₃

Every cuspidal automorphic representation $\pi$ of $\mathrm{GL}_2(\mathbb{A}_K)$ admits a strong functorial lift $\mathrm{Sym}^2(\pi)$ to $\mathrm{GL}_3(\mathbb{A}_K)$ matching Satake parameters $\mathrm{diag}(\alpha_v^2, \alpha_v\beta_v, \beta_v^2)$, which is cuspidal if and only if $\pi$ is not dihedral.

Let $K$ be a number field and let $\mathrm{Sym}^2$ from $\mathrm{GL}_2(\mathbb{C})$ to $\mathrm{GL}_3(\mathbb{C})$ be the three-dimensional irreducible symmetric-square representation of the dual group $\widehat{\mathrm{GL}_2}(\mathbb{C}) = \mathrm{GL}_2(\mathbb{C})$, sending a diagonal matrix $\mathrm{diag}(\alpha, \beta)$ to $\mathrm{diag}(\alpha^2, \alpha\beta, \beta^2)$. Let $\pi = \bigotimes'_v \pi_v$ be a cuspidal automorphic representation of $\mathrm{GL}_2(\mathbb{A}_K)$ with central character $\omega_\pi$.

Recall that $\pi$ is **dihedral** (monomial) if there exists a nontrivial quadratic idele class character $\eta$ of $K^\times \backslash \mathbb{A}_K^\times$ such that $\pi \otimes \eta \cong \pi$ (equivalently, $\pi$ is automorphically induced from an idele class character of the quadratic extension $E/K$ cut out by $\eta$).

**Theorem (Gelbart–Jacquet symmetric-square lift).** There exists a unique automorphic representation $\Pi = \mathrm{Sym}^2(\pi) = \bigotimes'_v \Pi_v$ of $\mathrm{GL}_3(\mathbb{A}_K)$ (or $\mathrm{Ad}(\pi) = \mathrm{Sym}^2(\pi) \otimes \omega_\pi^{-1}$, which is self-dual) such that:

1. **Local–global matching.** At every place $v$ of $K$, $\Pi_v$ is the local symmetric-square lift of $\pi_v$; in particular, at every unramified finite place $v$ with Satake parameter $A_{\pi_v} = \mathrm{diag}(\alpha_v, \beta_v)$, $\Pi_v$ is unramified with Satake parameter

    $$A_{\Pi_v} = \mathrm{diag}(\alpha_v^2,\; \alpha_v\beta_v,\; \beta_v^2) \in \mathrm{GL}_3(\mathbb{C}),$$

    and $L(s, \Pi \otimes \chi) = L(s, \pi, \mathrm{Sym}^2 \otimes \chi)$ for every idele class character $\chi$.
2. **Cuspidality criterion.** $\mathrm{Sym}^2(\pi)$ is a **cuspidal** automorphic representation of $\mathrm{GL}_3(\mathbb{A}_K)$ if and only if $\pi$ is **not dihedral**. If $\pi \cong \pi \otimes \eta$ for a nontrivial quadratic character $\eta$, then $\mathrm{Ad}(\pi)$ is an isobaric sum containing $\eta$ as a one-dimensional constituent.

## Expansion

- Define a global adjoint lift $A(\pi)$ of $\pi$ as an irreducible admissible representation $\bigotimes'_v A_v$ of $\mathrm{GL}_3(\mathbb A_K)$ for which $A_v$ is a [local adjoint lift](gelbart-jacquet-local-adjoint-lift.md) of $\pi_v$ at every place $v$ (Gelbart and Jacquet, 1978, §3.6)
- Prove that a local adjoint lift of an irreducible admissible representation $\rho$ of $\mathrm{GL}_2(F)$ is also a local adjoint lift of $\rho\otimes\nu$ for every local field $F$ and quasicharacter $\nu$ of $F^\times$ (stated without proof in Gelbart and Jacquet, 1978, §3.1)
- Find a source for the step that every [cuspidal automorphic representation](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md) of $\mathrm{GL}_2(\mathbb A_K)$ admits an idele class quasicharacter twist that is unitary.
- Find a source for the step that twisting a global adjoint lift $A(\pi)$ by the central quasicharacter $\omega_\pi$ of $\pi$ gives the local symmetric-square lift at every place.
- Prove that a nontrivial idele class character $\eta$ satisfying $\pi\otimes\eta\cong\pi$ satisfies $\eta^2=1$ (stated without proof in Gelbart and Jacquet, 1978, §3.7)
- Prove that two local adjoint lifts of the same irreducible admissible representation of $\mathrm{GL}_2(F)$ are equivalent when $F=\mathbb R$ or $F=\mathbb C$ (stated without proof in Gelbart and Jacquet, 1978, Proposition 3.2)
- Find a source for the step that an automorphic representation with the specified local symmetric-square lifts is unique up to equivalence.

## Depends on

- [Principle of Langlands functoriality](langlands-functoriality-principle.md), for the general notion of functorial transfer along $\mathrm{Sym}^2 \colon {}^L\mathrm{GL}_2 \to {}^L\mathrm{GL}_3$
- [Cogdell–Piatetski-Shapiro converse theorem for GLₙ](cogdell-piatetski-shapiro-converse-theorem-gln.md), for the $\mathrm{GL}_3$ converse theorem ($n - 2 = 1$ twists by characters)
- [Rankin–Selberg L-functions for GLₙ × GLₘ](../automorphic-representations-of-gl-n/rankin-selberg-l-functions-for-gl-n.md), for factoring $L(s, \pi \times \pi \otimes \chi)$ into $L(s, \pi, \mathrm{Sym}^2 \otimes \chi)$ and $L(s, \omega_\pi \chi)$
- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md)

## Proof depends on

- [Cogdell–Piatetski-Shapiro converse theorem for GLₙ](cogdell-piatetski-shapiro-converse-theorem-gln.md), for proving automorphy of $\mathrm{Sym}^2(\pi)$ from niceness of $\mathrm{GL}_1$-twists
- [Rankin–Selberg L-functions for GLₙ × GLₘ](../automorphic-representations-of-gl-n/rankin-selberg-l-functions-for-gl-n.md), for the analytic properties and pole analysis of the symmetric-square $L$-function
- [Strong multiplicity one for GLₙ](../automorphic-representations-of-gl-n/strong-multiplicity-one-for-gl-n.md), for uniqueness of the lift $\mathrm{Sym}^2(\pi)$ on $\mathrm{GL}_3(\mathbb{A}_K)$
- [Local adjoint lift and its defining factors](gelbart-jacquet-local-adjoint-lift.md)
- [Meromorphic continuation and functional equation of twisted adjoint L-functions](gelbart-jacquet-twisted-adjoint-functional-equation.md)
- [Cuspidal adjoint lift in the absence of nontrivial self-twists](gelbart-jacquet-nondihedral-cuspidal-adjoint-lift.md)
- [Automorphic noncuspidal adjoint lift in the quadratic self-twist case](gelbart-jacquet-dihedral-adjoint-lift.md)
- [Tensor product theorem](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md)

## Sources

- S. Gelbart and H. Jacquet, "A relation between automorphic representations of GL(2) and GL(3)", Ann. Sci. École Norm. Sup. (4) 11 (1978), 471–542, Theorem 9.3, pp. 534–541 ([Numdam](https://www.numdam.org/item/ASENS_1978_4_11_4_471_0/)).
- J. W. Cogdell, "Lectures on L-functions, converse theorems, and functoriality for GLₙ", Fields Institute Monographs 20, AMS, 2004, Lecture 11 (Functoriality) ([AMS](https://bookstore.ams.org/fim-20)).
- Version read for the located steps: the Numdam scan of the Gelbart–Jacquet article (73 pages, fetched 18 December 2026), SHA-256 319347503f91fe22bec22ce7519b9ebaf09921ec4de8756c51d155864b4fc16a.
