# Franel's bound for the discrepancy of Farey sequences

For a natural number $N$, let $F_N(0) < F_N(1) < \dots < F_N(L_N - 1)$ be the terms of the Farey
sequence of order $N$, and for $k < L_N$ let $\delta_{N,k} = F_N(k) - k/(L_N - 1)$. The statement that, for every real
$\varepsilon > 0$,

$$
\sum_{k=0}^{L_N - 1} \delta_{N,k}^2 = O\bigl(N^{-1 + \varepsilon}\bigr) \quad (N \to \infty).
$$

This is the Riemann hypothesis read through the Franel–Landau theorem, which states that the
Riemann hypothesis holds if and only if the bound holds for every $\varepsilon > 0$.

## Remarks

**The source's claims beyond the statement above.** Tomás (*J. Integer Seq.* 25 (2022), Article 22.1.5, abstract) writes: "Franel’s famous formulation of Riemann’s hypothesis uses the summation of distances between irreducible fractions and evenly spaced points in [0, 1]." In his Introduction he writes: "Riemann’s hypothesis implies that the irreducible fractions tend to be regularly distributed in [0, 1]. A formulation of this statement follows [2, 3]", his references [2] and [3] being J. Franel's and E. Landau's notes of 1924 in the *Nachrichten* of the Göttingen society.

Bombieri (2006, p. 108) writes: "In the opinion of many mathematicians, the Riemann hypothesis, and its extension to general classes of L-functions, is probably the most important open problem in pure mathematics today." In a joint statement of 21 November 2026, the Lean FRO and the Mathlib Initiative write: "We hereby certify that both the statement and the proof of the Riemann Hypothesis are correct." They write that "the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann Hypothesis."

## Proof depends on

- [Riemann hypothesis](zeros-of-the-riemann-zeta-function/riemann-hypothesis.md)
- [Franel–Landau theorem](franel-landau.md)

## Sources

- J. Franel, *Les suites de Farey et le problème des nombres premiers*, Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. 1924, 198–201, for the equivalence, as stated in the Wikipedia article "Farey sequence", section "Riemann hypothesis", <https://en.wikipedia.org/wiki/Farey_sequence>.
- R. Tomás, Partial Franel sums, *J. Integer Seq.* 25 (2022), Article 22.1.5, abstract and Introduction, https://cs.uwaterloo.ca/journals/JIS/VOL25/Tomas/tomas5.pdf.
- E. Bombieri, The Riemann Hypothesis, in The Millennium Prize Problems (J. Carlson, A. Jaffe and A. Wiles, eds.), Clay Mathematics Institute and American Mathematical Society, 2006, §1, p. 108, quoted from the Clay Mathematics Institute's PDF of the book, https://www.claymath.org/library/monographs/MPPc.pdf.
- Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis, joint statement, 21 November 2026 (byline as revised on 23 November 2026), https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
