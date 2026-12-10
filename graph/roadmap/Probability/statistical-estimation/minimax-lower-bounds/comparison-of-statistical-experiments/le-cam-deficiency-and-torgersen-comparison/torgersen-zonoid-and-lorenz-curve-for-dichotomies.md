# Torgersen's zonoid and Lorenz-curve characterization for dichotomies

For dichotomies $\mathcal{E} = \{P_0, P_1\}$ and $\mathcal{F} = \{Q_0, Q_1\}$, Blackwell dominance is equivalent to inclusion of their Neyman–Pearson testing zonoids (dominance of their Lorenz / power curves $\beta_{\mathcal{E}} \ge \beta_{\mathcal{F}}$), and exact Le Cam deficiency equals the supremum weighted Bayes testing-error gap.

Let $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_0, P_1\})$ and $\mathcal{F} = (\mathcal{Y}, \mathcal{B}, \{Q_0, Q_1\})$ be statistical dichotomies ($\Theta = \{0, 1\}$). Define the *testing zonoid* (risk set of randomized tests) of $\mathcal{E}$ by

$$
Z(\mathcal{E}) = \left\{ \left(\int_{\mathcal{X}} \varphi\,dP_0,\; \int_{\mathcal{X}} \varphi\,dP_1\right) : \varphi : \mathcal{X} \to [0, 1] \text{ measurable} \right\} \subseteq [0, 1]^2,
$$

its upper boundary *Neyman–Pearson power curve* (equivalently *Lorenz / ROC curve*) for $\alpha \in [0, 1]$ by

$$
\beta_{\mathcal{E}}(\alpha) = \sup\left\{ \int_{\mathcal{X}} \varphi\,dP_1 : \varphi : \mathcal{X} \to [0, 1] \text{ measurable},\; \int_{\mathcal{X}} \varphi\,dP_0 \le \alpha \right\},
$$

and its *Bayes testing risk* for prior weight $t \in [0, 1]$ (with $0$–$1$ loss) by

$$
B_{\mathcal{E}}(t) = \inf_{0 \le \varphi \le 1} \left( (1 - t)\int_{\mathcal{X}} \varphi\,dP_0 + t \int_{\mathcal{X}} (1 - \varphi)\,dP_1 \right) = \frac{1}{2}\Bigl(1 - \|(1 - t)P_0 - t P_1\|_1\Bigr).
$$

Then:

1. $Z(\mathcal{E})$ is a compact, convex, centrally symmetric subset of $[0, 1]^2$ with $(0, 0), (1, 1) \in Z(\mathcal{E})$, bounded above by the concave nondecreasing curve $\alpha \mapsto \beta_{\mathcal{E}}(\alpha)$ and below by $\alpha \mapsto 1 - \beta_{\mathcal{E}}(1 - \alpha)$.
2. $\mathcal{E} \succeq \mathcal{F}$ if and only if $Z(\mathcal{F}) \subseteq Z(\mathcal{E})$, equivalently $\beta_{\mathcal{E}}(\alpha) \ge \beta_{\mathcal{F}}(\alpha)$ for all $\alpha \in [0, 1]$, equivalently $B_{\mathcal{E}}(t) \le B_{\mathcal{F}}(t)$ for all $t \in [0, 1]$.
3. Under the $L^1$-norm convention $\delta(\mathcal{E}, \mathcal{F}) = \inf_T \max_{i \in \{0, 1\}} \|T P_i - Q_i\|_1$, the exact one-sided deficiency is

$$
\delta(\mathcal{E}, \mathcal{F}) = 2 \sup_{t \in [0, 1]} \bigl(B_{\mathcal{E}}(t) - B_{\mathcal{F}}(t)\bigr) = \sup_{t \in [0, 1]} \Bigl(\|(1 - t)Q_0 - t Q_1\|_1 - \|(1 - t)P_0 - t P_1\|_1\Bigr).
$$

In particular, evaluating at $t = 1/2$ gives the explicit total-variation lower bound $\delta(\mathcal{E}, \mathcal{F}) \ge d_{\mathrm{TV}}(Q_0, Q_1) - d_{\mathrm{TV}}(P_0, P_1)$ (and $\delta_{\mathrm{TV}}(\mathcal{E}, \mathcal{F}) = \frac{1}{2}\delta(\mathcal{E}, \mathcal{F}) \ge \frac{1}{2}(d_{\mathrm{TV}}(Q_0, Q_1) - d_{\mathrm{TV}}(P_0, P_1))$).

## Proof sketch

Compactness and convexity of $Z(\mathcal{E})$ follow from weak-$*$ compactness of the unit ball of $L^\infty(\mathcal{X}, P_0 + P_1)$ (Banach–Alaoglu–Bourbaki) and central symmetry under $\varphi \mapsto 1 - \varphi$; the Neyman–Pearson lemma identifies the upper boundary points as the likelihood-ratio tests, giving $B_{\mathcal{E}}(t) = \int \min((1-t)dP_0, t\,dP_1) = \frac{1}{2}(1 - \|(1-t)P_0 - t P_1\|_1)$.

For (3), by Le Cam's randomization criterion on $\Theta = \{0, 1\}$, $\delta(\mathcal{E}, \mathcal{F}) \le \varepsilon$ holds iff for every finite $D$, every $W : \{0, 1\} \times D \to [0, 1]$, and every prior $(1-t, t)$, the Bayes risk gap satisfies $r_t(\mathcal{E}, W) - r_t(\mathcal{F}, W) \le \varepsilon/2$. Because any concave function $\psi(z) = \min_{a \in D} ((1-z) W(0, a) + z W(1, a))$ on $[0, 1]$ is a nonnegative integral combination of tent functions $z \mapsto \min((1-t)(1-z), t z)$ corresponding to binary tests with $0$–$1$ loss, the supremum of Bayes-risk gaps over all finite decision problems is achieved already by binary hypothesis-testing problems ($|D| = 2$, $0$–$1$ loss). Hence $\delta(\mathcal{E}, \mathcal{F}) = 2\sup_{t \in [0, 1]} (B_{\mathcal{E}}(t) - B_{\mathcal{F}}(t))$, and (2) is the specialization $\varepsilon = 0$ via Legendre duality between $B_{\mathcal{E}}(t)$ and $\beta_{\mathcal{E}}(\alpha)$.

## Depends on

- [Blackwell informativeness preorder](../blackwell-sherman-stein-randomization/blackwell-informativeness-preorder.md)
- [Le Cam's randomization criterion for epsilon-deficiency](le-cam-randomization-criterion.md)
- [Neyman–Pearson lemma](../../../../hypothesis-testing/neyman-pearson-dominated-two-simple.md)
- [Total variation norm is twice the supremum over events](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/tv-dist-eq-two-mul-total-variation-dist.md)

## Proof depends on

- [Le Cam's randomization criterion for epsilon-deficiency](le-cam-randomization-criterion.md)
- [Neyman–Pearson lemma](../../../../hypothesis-testing/neyman-pearson-dominated-two-simple.md)
- [Optimal test Error](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/optimal-test-error.md)
- [Total variation is attained at a Hahn set](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/total-variation-dist-eq-of-is-hahn-decom.md)
- [Banach–Alaoglu–Bourbaki theorem](../../../../../Analysis/banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md)

## Sources

- E. N. Torgersen, "Comparison of experiments when the parameter space is finite", *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 16 (1970), 219–249, Theorem 1, [DOI:10.1007/BF00534598](https://doi.org/10.1007/BF00534598).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Theorem 3.3.1 and Section 6.4, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Theorem 54.4, [DOI:10.1515/9783110850826](https://doi.org/10.1515/9783110850826).
