# Freedman's inequality for bounded martingale differences

Let $n\ge1$, let $(\mathcal G_i)_{1\le i\le n+1}$ be a filtration on a probability space, and let $\ell_i$ be a real-valued $\mathcal G_{i+1}$-measurable random variable for each $1\le i\le n$. Fix $M,v>0$ and suppose that, almost surely,

$$
\mathbb E[\ell_i\mid\mathcal G_i]=0
\quad\text{and}\quad |\ell_i|\le M
\qquad(1\le i\le n),
\qquad \sum_{i=1}^n\mathbb E[\ell_i^2\mid\mathcal G_i]\le v.
$$

Then for every $\varepsilon\ge0$,

$$
\Pr\Bigl[\sum_{i=1}^n\ell_i\ge\varepsilon\Bigr]\le\exp\Bigl(-\frac{\varepsilon^2}{2(v+M\varepsilon/3)}\Bigr).
$$

For adaptive processes with discrete steps, [Freedman's maximal inequality for adaptive supermartingales](freedman-maximal-inequality.md) states the tail bound in maximal form, with the predictable quadratic variation inside the event.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales, submartingales and supermartingales](../../martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Bennett's one-step moment generating function bound](bennett-one-step-mgf-bound.md)
- [Bennett's inequality and its Bernstein relaxation](bennett-inequality.md)

## Proof outline

Put $X_i=\ell_i/M$ and $V_i=\mathbb E[X_i^2\mid\mathcal G_i]$ for $i\le n$, and $X_i=V_i=0$ for $i>n$, with the σ-fields $\mathcal F_i=\mathcal G_{i+1}$; then $|X_i|\le1$, $\mathbb E[X_i\mid\mathcal F_{i-1}]=0$ and $T_n=\sum_{i\le n}V_i\le v/M^2$. For $s\ge0$ and $e(s)=e^s-1-s$, Bennett's one-step bound applied conditionally on $\mathcal G_i$ gives $\mathbb E[e^{sX_i}\mid\mathcal G_i]\le\exp(e(s)V_i)$, so $\exp(sS_k-e(s)T_k)$, with $S_k=\sum_{i\le k}X_i$ and $T_k=\sum_{i\le k}V_i$, is a nonnegative supermartingale with mean at most $1$ (Freedman's Lemma (1.3) and Corollary (1.4)). Markov's inequality on the event $\{S_n\ge a,\ T_n\le b\}$ and the choice $s=\ln(1+a/b)$ give Freedman's bound $\bigl(\tfrac{b}{a+b}\bigr)^{a+b}e^a=\exp(-b\,h(a/b))$, where $h(u)=(1+u)\ln(1+u)-u$ (his Theorem (1.6)). With $a=\varepsilon/M$ and $b=v/M^2$, the Bernstein relaxation $h(u)\ge\frac{u^2}{2(1+u/3)}$ gives the displayed bound, the scalar case $d=1$ of Tropp's Theorem 1.2. For $\delta\in(0,1)$, the deviation $\varepsilon=\sqrt{2v\log(1/\delta)}+\frac23M\log(1/\delta)$ makes the right side at most $\delta$, by the inversion on [Bennett's inequality](bennett-inequality.md), so $\sum_{i=1}^n\ell_i\le\varepsilon$ with probability at least $1-\delta$.

## Sources

- J. A. Tropp, "Freedman's inequality for matrix martingales", *Electronic Communications in Probability* 16 (2011), 262–270, doi:[10.1214/ECP.v16-1624](https://doi.org/10.1214/ECP.v16-1624): Theorem 1.1, the statement for real-valued martingales, attributed to Freedman's Theorem (1.6) (Section 1.2, p. 263), and Theorem 1.2 with $d=1$ (Section 1.4, p. 264), proved in Section 3 (p. 269).
- D. A. Freedman, "On Tail Probabilities for Martingales", *The Annals of Probability* 3(1), 1975, 100–118, Section 1: the setting (1.1), Lemma (1.3), Corollary (1.4) and the Main Inequality (1.5), p. 101, and Theorem (1.6), p. 102.
- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", *Proceedings of the 34th Conference on Learning Theory*, PMLR 134 (2021), 4532–4576, Appendix B.1, Lemma 11 and its applications in Lemmas 13–14. [Published paper](https://proceedings.mlr.press/v134/zhou21a.html).
