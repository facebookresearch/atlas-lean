# Input-tail bound for centered Radon maximal averages

**Lemma (Kinnunen, truncation in the proof of Theorem 2.22, as directed by Theorem 4.36).** Let $n\ge 1$. There exists $A_n>0$, depending only on $n$, such that the following holds. Let $\mu$ be a positive Radon measure on $\mathbb R^n$, and put $S=\operatorname{supp}\mu$. Write $M_\mu$ for the centered maximal operator formed with closed balls and with $\mu$ in both the integral and the denominator. For $1<p<\infty$, $f\in L^p(\mathbb R^n;\mu)$, and $\lambda>0$,

$$
\mu\bigl(\{x\in S:M_\mu f(x)>\lambda\}\bigr)
\le \frac{2A_n}{\lambda}\int_{\{|f|>\lambda/2\}} |f|\,d\mu.
$$

Choose $A_n>0$ from the weak type $(1,1)$ estimate in Theorem 4.36, which is uniform over positive Radon measures on $\mathbb R^n$. Let $f_1$ equal $f$ on $\{|f|>\lambda/2\}$ and zero elsewhere, and set $f_2=f-f_1$. On the tail, $|f|\le (\lambda/2)^{1-p}|f|^p$, so $f_1$ is integrable. Since $|f_2|\le\lambda/2$, the essential-supremum bound gives $M_\mu f_2\le\lambda/2$ on $S$. The triangle inequality on each ball gives $M_\mu f\le M_\mu f_1+M_\mu f_2$. Thus $M_\mu f(x)>\lambda$ implies $M_\mu f_1(x)>\lambda/2$, and weak type one at height $\lambda/2$ gives the displayed estimate.

For the Lebesgue-measure case, see [Input-tail bound for centered maximal averages](../../../../Analysis/harmonic-analysis/real-variable-methods/level-set-bounds-for-centered-maximal-averages/input-tail-bound-for-centered-maximal-averages.md).

## Depends on

- [Centered maximal function relative to a Radon measure](centered-maximal-function-relative-to-a-radon-measure.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Essential-supremum bound for centered Radon maximal averages](essential-supremum-bound-for-centered-radon-maximal-averages.md)
- [Weak type one for centered Radon maximal averages](weak-estimate-from-original-balls-with-bounded-overlap.md)

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§2.2, Theorem 2.22, proof, p. 45](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=48) (truncation at half the level and weak type estimate on the integrable part); [§4.5, Theorem 4.36, p. 111](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=114) (weak type estimate for the Radon operator and direction to use the same argument).
