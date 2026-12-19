# Colmez's Fundamental Lemma

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, $C$ the completion of $\bar K$, $U = P_{1,1}^+ = \{u \in B_{\mathrm{cris}}^+ : \varphi(u) = pu\}$, and $B_2 = B_{\mathrm{dR}}^+ / \operatorname{Fil}^2 B_{\mathrm{dR}}$, with $\theta \colon B_2 \to C$ induced by $\theta$ and kernel $C(1) = \operatorname{Fil}^1 B_{\mathrm{dR}}/\operatorname{Fil}^2 B_{\mathrm{dR}}$. The map $U \to B_2$ is injective and fits into the commutative diagram of exact rows $0 \to \mathbb{Q}_p(1) \to U \to C \to 0$ over $0 \to C(1) \to B_2 \to C \to 0$, with $\mathbb{Q}_p(1) = \mathbb{Q}_p t$. Let $h \ge 2$, let $\lambda_1, \dots, \lambda_h \in C$ be not all zero, and let

$$Y = \{(u_1, \dots, u_h) \in U^h : \exists\, c \in C \ \forall i, \ \theta(u_i) = c\lambda_i\},$$

a $\mathbb{Q}_p$-subspace of $U^h$ containing $\mathbb{Q}_p(1)^h$. Let $b_1, \dots, b_h \in B_2$ be not all zero with $\sum_i \lambda_i \theta(b_i) = 0$, and let $\rho \colon Y \to B_2$, $(u_1, \dots, u_h) \mapsto \sum_i b_i u_i$, a $\mathbb{Q}_p$-linear map. Then $\operatorname{Im} \rho \subseteq C(1)$, and either

1. $\operatorname{Im} \rho = \rho(\mathbb{Q}_p(1)^h)$, so that $\dim_{\mathbb{Q}_p} \operatorname{Im} \rho \le h$; or
2. $\operatorname{Im} \rho = C(1)$ and $\dim_{\mathbb{Q}_p} \operatorname{Ker} \rho = h$.

## Depends on

- [Frobenius eigenspaces of B_cris^+ and the ring B_e](frobenius-eigenspaces-of-b-cris-plus.md), for $U = P_{1,1}^+$ and the exact sequence $0 \to \mathbb{Q}_p t \to U \to C \to 0$
- [de Rham representations](../de-rham-representations.md), for $B_{\mathrm{dR}}^+$, $\theta$, $t$ and the filtration
- [Cyclotomic character and Tate twists](../../../cyclotomic-character/exists-cyclotomic-character-tate-twists.md), for the twists $\mathbb{Q}_p(1)$ and $C(1)$

## Proof depends on

- [Steps of the proof of Colmez's Fundamental Lemma](colmez-fundamental-lemma-steps.md), for Proposition 7.42 (the map $\delta = \sum_{i<h} \mu_i \theta \circ \varphi^i \colon P_{h,1}^+ \to C$ is onto with kernel of $\mathbb{Q}_p$-dimension $h$) and Corollary 7.49 (for $\lambda_i$ linearly independent over $\mathbb{Q}_p$, elements $a_1, \dots, a_h \in P_{h,1}^+$ with $\sum_i \lambda_i \theta(\varphi^j(a_i)) = 0$ for $0 \le j < h$ and $\det(\varphi^{i-1}(a_j)) \ne 0$), with the factorisation $A' = PB$ that follows it
- [Frobenius maps the elements with all Frobenius iterates in Fil^0 into B_cris^+](a-cris-and-b-cris/frobenius-of-b-cris-zero.md), for Theorem 7.26 (1): to see $x = \sum_i a_i u_i / t \in B_{\mathrm{cris}}^+$ it suffices that $\theta(\varphi^j(tx)) = 0$ for all $j$
- [Lubin–Tate elements in B_cris^+](lubin-tate-elements.md), for $P_{h,1}^+$ and its Frobenius structure through which $\alpha \colon Y \to P_{h,1}^+$ is defined
- the reduction (step 2 of the proof) from arbitrary $\lambda_i$ to $\mathbb{Q}_p$-linearly independent ones through the bijection $Y \cong Y' \oplus \mathbb{Q}_p(1)^{h-h'}$ of (7.71), which is linear algebra
- [Frobenius eigenspace model for Colmez's constraint space](colmez-constraint-space-frobenius-model.md)
- [Coordinate splitting for dependent parameters in Colmez's lemma](colmez-dependent-parameter-splitting.md)

## Expansion


The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by P. Colmez and J.-M. Fontaine, "Construction des représentations p-adiques semi-stables", Invent. Math. 140 (2000), 1–43 (locator to be checked). For independent parameters, the [Frobenius eigenspace model](colmez-constraint-space-frobenius-model.md) gives the isomorphism (7.69) and its inverse. For dependent parameters, the [coordinate splitting](colmez-dependent-parameter-splitting.md) separates a basis of the parameter span from the redundant coordinates and gives the transformed formula for $\rho$. The remaining expansion is the reduction of $\rho$ in the independent case to the Frobenius functional in Proposition 7.42, together with separate treatments of that proposition's surjectivity and kernel calculation and the period-matrix construction following Corollary 7.49.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.4.1, the setup (7.40)–(7.41) and Theorem 7.41, p. 176; the paragraph after Corollary 7.49 defining $A$, $A'$, $P$, $B$, p. 188; §7.4.3, the proof of Theorem 7.41, pp. 189–190. Fontaine–Ouyang credit the lemma to Colmez ("The Fundamental Lemma of Colmez") and state that their proof improves the one in J. Plût's thesis, *Espaces de Banach analytiques p-adiques et espaces de Banach-Colmez*, Université Paris-Sud XI, 2009 (their Preface, item (c) of "Attention").
