# Zhang–Yeung non-Shannon information inequality

Zhang and Yeung found the first linear information inequality for four random variables that does not follow from the Shannon inequalities, showing that the closure of the entropy region strictly differs from the Shannon outer bound.

**Theorem (Zhang–Yeung, 1998).** For any jointly distributed discrete random variables $A, B, C, D$ with finite entropies,

$$
2I(C; D) \le I(A; B) + I(A; C, D) + 3I(C; D \mid A) + I(C; D \mid B).
$$

This inequality is not implied by the basic (Shannon) inequalities, the nonnegativity of conditional mutual informations. Consequently, for $n = 4$ random variables, $\overline{\Gamma^*_4} \subsetneq \Gamma_4$, where $\Gamma^*_4 \subseteq \mathbb{R}^{15}$ is the set of entropic vectors and $\Gamma_4$ is the polyhedral cone cut out by the Shannon inequalities.

## Expansion

A proof with one auxiliary variable (Dougherty, Freiling and Zeger): by the copy lemma there is a random variable $R$, jointly distributed with $(A, B, C, D)$, such that $(C, D, R)$ has the same joint law as $(C, D, A)$ and $I(A, B; R \mid C, D) = 0$ ($R$ is a copy of $A$ over $(C, D)$, conditionally independent of $(A, B)$ given $(C, D)$). Writing the inequality, after this relabelling, as a sum of five-variable conditional mutual informations, the terms that vanish by the two copy conditions are removed and the remaining terms are nonnegative Shannon terms; the derivation is written out step by step in the cited paper (Section III, Theorem 3, whose variables are related to ours by swapping $A \leftrightarrow C$ and $B \leftrightarrow D$). Non-implication: the polymatroid $h$ on $\{A, B, C, D\}$ with $h(X) = 2$ for each single variable, $h(AB) = 4$, $h(S) = 3$ for the other five pairs, and $h(S) = 4$ for every set of three or four variables satisfies all Shannon inequalities, but the right-hand side minus the left-hand side of the inequality evaluates to $-1$ at $h$, so $h \in \Gamma_4 \setminus \overline{\Gamma^*_4}$.

Key unstated prerequisites needed before this node is ready for formalization:

- The copy lemma: existence of a conditionally independent copy of a variable over a pair of variables.
- Expansion of the inequality into five-variable conditional mutual informations, as in the cited one-copy proof.
- Verification that the displayed polymatroid satisfies the elemental Shannon inequalities and violates the inequality.

## Depends on

- [Conditional mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)

## Proof depends on

- [Conditional mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)
- [Chain rule for mutual information](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information-chain-rule.md)
- [Submodularity of marginal entropy](../../shearer-s-entropy-inequality/shearer-marginal-entropy-submodular.md)

## Sources

- Z. Zhang and R. W. Yeung, "On characterization of entropy function via information inequalities", *IEEE Transactions on Information Theory* 44(4) (1998), 1440–1452, [doi:10.1109/18.681320](https://doi.org/10.1109/18.681320) (the main theorem: the inequality and its non-Shannon character).
- R. Dougherty, C. Freiling and K. Zeger, "Non-Shannon information inequalities in four random variables", arXiv:1104.3602 (2011), [arxiv.org/abs/1104.3602](https://arxiv.org/abs/1104.3602) (Lemma 2, the copy lemma, and Section III, Theorem 3: a one-copy derivation of the inequality; cited beside the settling source above).
