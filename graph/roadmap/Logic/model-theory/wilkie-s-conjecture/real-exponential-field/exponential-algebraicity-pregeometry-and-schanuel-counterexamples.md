# Exponential algebraic closure as a pregeometry and essential counterexamples to the Schanuel property

Let $F$ be any (total) exponential field of characteristic $0$, with free $E$-ring exponential algebraic closure $\operatorname{ecl}^F$ and derivation closure $\operatorname{cl}^F$.

1. **Pregeometry and agreement with derivations.** The operator $\operatorname{ecl}^F$ is a pregeometry on $F$ (a closure operator of finite character satisfying the Steinitz exchange property), and $\operatorname{ecl}^F(C) = \operatorname{cl}^F(C)$ for every subset $C \subseteq F$; moreover, $\operatorname{ecl}^F(C)$ is an $E$-subfield of $F$.
2. **Relative predimension inequality and dimension characterization.** Let $\dim^F$ be the dimension function associated with the pregeometry $\operatorname{ecl}^F$. For every $\operatorname{ecl}^F$-closed subfield $C \subseteq F$ and every finite tuple $\bar{x} = (x_1, \dots, x_n) \in F^n$ ($n \ge 0$; for $n = 0$ both sides equal $0$),

    $$
    \delta(\bar{x} / C) = \delta_{\mathrm{sub}}(\bar{x} / C) = \operatorname{td}\bigl(\bar{x}, \exp(\bar{x}) / C\bigr) - \operatorname{ldim}_{\mathbb{Q}}(\bar{x} / C) \ge \dim^F(\bar{x} / C).
    $$

    Furthermore, for $C = \operatorname{ecl}^F(\emptyset)$,

    $$
    \dim^F(\bar{x}) = \min\Bigl\{\delta\bigl(\bar{x}\bar{y} / \operatorname{ecl}^F(\emptyset)\bigr) \;\Big|\; \bar{y} \text{ a finite tuple in } F\Bigr\}.
    $$

3. **Essential counterexamples lie in $\operatorname{ecl}^F(\emptyset)$.** If $\bar{a}$ is an essential counterexample to the Schanuel property in $F$, then every coordinate of $\bar{a}$ belongs to $\operatorname{ecl}^F(\emptyset)$. In particular, since $\operatorname{ecl}^{\mathbb{C}}(\emptyset)$ and $\operatorname{ecl}^{\mathbb{R}}(\emptyset)$ are countable, there are at most countably many essential counterexamples to Schanuel's conjecture in $\mathbb{C}_{\exp}$ and in $\mathbb{R}_{\exp}$.

## Depends on

- [Khovanskii systems and exponential algebraic closure](khovanskii-systems-and-exponential-algebraic-closure.md)
- [Schanuel predimension, the Schanuel property, and essential counterexamples](schanuel-predimension-and-schanuel-property.md)

## Proof depends on

- [Compactness theorem for first-order logic](../../compactness-theorem-for-first-order-logic.md): used in Kirby (`arXiv:0810.4285v2`, §4, Proposition 4.5, p. 6) to prove finite character of the derivation closure $\operatorname{cl}^R$
- Ax's differential Schanuel theorem (stated in Kirby, `arXiv:0810.4285v2`, §5, Theorem 5.1, p. 7, citing Ax 1971, Theorem 3 (not read; unverified)) and the differential independence step from Ax's proof (Fact 6.4, p. 10, citing Kirby 2007, Proposition 3.7 (not read; unverified)): yield the relative predimension inequality for $\operatorname{cl}^F$ (Corollary 5.2, p. 7) and extend $E$-derivations along strong extensions of exponential-graph-generated partial $E$-fields (Theorem 6.3, pp. 9–10)

## Remarks

This page states Kirby's results for total $E$-fields; Kirby (`arXiv:0810.4285v2`, §1 and §5–7, pp. 1–2, 7–11) proves Theorems 1.1–1.3 and Proposition 7.2 via strong extensions of partial $E$-fields. Note that the unconditional relative predimension inequality in part (2) (called a weak form of the Schanuel property in Kirby, §1, p. 1) is distinct from Macintyre and Wilkie's Weak Schanuel Conjecture referenced on [Decidability of the real exponential field (open problem)](decidability-of-the-real-exponential-field-open-problem.md).

## Sources

- J. Kirby, "Exponential algebraicity in exponential fields", *Bulletin of the London Mathematical Society* 42(5) (2010), 879–890, doi:10.1112/blms/bdq044 (not read; unverified), read in arXiv:0810.4285v2 (10 November 2008, <https://arxiv.org/abs/0810.4285v2>), whose numbering and page numbers are used: §1, Theorems 1.1–1.4, pp. 1–2; §3, Lemma 3.3 and Remark 3.4, p. 4; §4, Propositions 4.5 and 4.7, p. 6; §5, Theorem 5.1 and Corollary 5.2, p. 7; §6, Theorem 6.3 and Fact 6.4, pp. 9–10; §7, Propositions 7.1–7.2 and proofs of Theorems 1.3–1.4, pp. 10–11.
