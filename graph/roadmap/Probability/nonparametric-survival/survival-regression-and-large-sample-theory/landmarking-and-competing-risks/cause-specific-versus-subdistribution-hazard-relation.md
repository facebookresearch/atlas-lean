# Cause-specific versus subdistribution hazard identity

When the cumulative incidence of the cause of interest is differentiable, the Fine–Gray subdistribution hazard of that cause equals the cause-specific hazard multiplied by the ratio of overall survival to one minus the cause's cumulative incidence, so it never exceeds the cause-specific hazard.

**Theorem.** Let $P$ be a probability measure, $T$ a measurable failure time with $T > 0$ almost surely, and $J$ a failure cause with finitely many values, each level set $\{J = j\}$ measurable; let $c$ be a cause. Let $S(t) = P(T > t)$ be the [survival function](survival.md) and $F_j(t) = P(T \le t, J = j)$ the [cumulative incidence function](../../fine-gray-subdistribution-hazards/part-01/cif.md) of cause $j$. Let

$$\lambda_c(t) = \lim_{h \to 0^+} \frac{P(t < T \le t + h,\ J = c \mid T > t)}{h}$$

be the [cause-specific hazard](cause-specific-hazard.md) and

$$\tilde\lambda_c(t) = \lim_{h \to 0^+} \frac{P\big(t \le T < t + h,\ J = c \mid T \ge t \text{ or } (T < t,\ J \ne c)\big)}{h}$$

the Fine–Gray [subdistribution hazard](../../fine-gray-subdistribution-hazards/part-07/subdist-hazard.md) of cause $c$ (each an unspecified real number where its limit does not exist). Assume that $F_c$ is differentiable on $[0, \infty)$, with a one-sided derivative at $0$. Then for every $t \ge 0$ with $S(t) > 0$:

**1. (Exact scaling identity.)**

$$\tilde{\lambda}_c(t) = \frac{S(t)}{1 - F_c(t)}\,\lambda_c(t) = \frac{S(t)}{S(t) + \sum_{j \ne c} F_j(t)}\,\lambda_c(t).$$

**2. (Dominance inequality.)** $0 \le \tilde{\lambda}_c(t) \le \lambda_c(t)$, and if $\lambda_c(t) > 0$, then $\tilde{\lambda}_c(t) = \lambda_c(t)$ if and only if $\sum_{j \ne c} F_j(t) = 0$.

## Sources

- J. Beyersmann, A. Allignol, and M. Schumacher, *Competing Risks and Multistate Models with R*, Springer (2012), Chapter 3 (exact relation $\tilde{\alpha}_1(t) = (S(t) / (1 - F_1(t))) \alpha_1(t)$), <https://doi.org/10.1007/978-1-4614-2035-4>.
- P. K. Andersen, R. B. Geskus, T. de Witte, and H. Putter, "Competing risks in epidemiology: possibilities and pitfalls", *International Journal of Epidemiology* 41(3) (2012), 861–870, <https://doi.org/10.1093/ije/dyr213>.
- H. Putter, M. Schumacher and H. C. van Houwelingen, "On the relation between the cause-specific hazard and the subdistribution rate for competing risks data: The Fine–Gray model revisited", *Biometrical Journal* 62(3) (2020), 790–807, PMC7216972, Sect. 2.1, Eq. (2), and Sect. 2.2, Eq. (3) and after it, for two competing risks, the second the union of all other risks; the equality case in item 2 is not in the source.
