# Essential-supremum bound for centered Radon maximal averages

**Lemma (Kinnunen, Theorem 4.36, using the argument of Lemma 2.9).** Let $n\ge 1$, let $\mu$ be a positive Radon measure on $\mathbb R^n$, and let $g\in L^\infty(\mathbb R^n;\mu)$. If $M_\mu g$ is the centered maximal function formed with closed balls and with $\mu$ in both the integral and the denominator, then for every $x\in\operatorname{supp}\mu$,

$$
M_\mu g(x)\le \|g\|_{L^\infty(\mu)}.
$$

Each closed ball of positive radius centered at such an $x$ has positive, finite $\mu$-measure. Integrating the almost-everywhere bound on $|g|$ over the ball and dividing by its measure bounds the average by the same essential supremum. Taking the supremum over radii preserves this bound.

For the Lebesgue-measure case, see [Essential supremum bound for centered maximal averages](../../../../Analysis/harmonic-analysis/real-variable-methods/level-set-bounds-for-centered-maximal-averages/essential-supremum-bound-for-centered-maximal-averages.md).

## Depends on

- [Centered maximal function relative to a Radon measure](centered-maximal-function-relative-to-a-radon-measure.md)

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§4.5, Theorem 4.36, proof, p. 111](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=114) (invokes the $L^\infty(\mu)$ estimate); [§2.2, Lemma 2.9, p. 38](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=41) (bound on each average in the Lebesgue-measure case).
