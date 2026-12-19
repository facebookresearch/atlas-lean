# Lindelöf bound for the Riemann zeta function

The statement that for every real $\varepsilon > 0$ there are real constants $C$ and $t_0$ such that

$$
|\zeta(\sigma + it)| \le C |t|^{\varepsilon}
$$

for all real $\sigma$ and $t$ with $1/2 \le \sigma \le 1$ and $|t| \ge t_0$. On the critical line
this is the Lindelöf hypothesis, $\zeta(1/2 + it) = O(|t|^{\varepsilon})$.

It follows from the Riemann hypothesis by the conditional bound of the same form.

## Remarks

**The source's claims beyond the statement above.** Harper (2020, §2; quoted from the seminar text, Séminaire Bourbaki no 1159 (March 2019), p. 8) recalls the classical Lindelöf Hypothesis, a consequence of the Riemann Hypothesis, which predicts |ζ(1/2 + it)| ≪_ε t^ε for every ε > 0 once t is large. Venkatasubbareddy and Sankaranarayanan (*INTEGERS* 24 (2024), Article A110, Lemma 8, (24)) state that, under the Riemann hypothesis, $\zeta(\sigma + it) = \mathcal{O}(|t|^\epsilon)$ (24) when $\frac{1}{2} \le \sigma \le 1$ and $|t| \ge t_0$. In a joint statement of 21 November 2026, the Lean FRO and the Mathlib Initiative certify as correct the Riemann Hypothesis's statement and its proof, and say that Alpöge’s library establishes precisely Mathlib’s formulation of the Riemann Hypothesis.

## Proof depends on

- [Riemann hypothesis](../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/riemann-hypothesis.md)
- [Lindelöf bound from the Riemann hypothesis](../../../arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers/mean-value-of-2-n-over-squareful-numbers/zeta-le-rpow-of-riemann-hypothesis.md)

## Sources

- Kampamolla Venkatasubbareddy and Ayyadurai Sankaranarayanan, *On the Distribution of the Restricted Sequence of Integers 2^{ω(n)}*, INTEGERS 24 (2024), Article A110, Lemma 8, (24), for the bound under the Riemann hypothesis.
- A. J. Harper, The Riemann zeta function in short intervals [after Najnudel, and Arguin, Belius, Bourgade, Radziwiłł and Soundararajan], Séminaire Bourbaki, exposé 1161, Astérisque 422 (2020), 391–414, https://doi.org/10.24033/ast.1140 (quoted from the seminar text, no 1159, March 2019, https://www.bourbaki.fr/TEXTES/Exp1159-Harper.pdf).
- Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis, joint statement, 21 November 2026 (byline as revised on 23 November 2026), https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
