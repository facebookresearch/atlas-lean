# Almost-sure recurrence of finite potential patterns

Let $d\ge 1$ be an integer, let $(\Omega,\mathcal F,\mathbb P)$ be a probability space with $\mathbb P$ a [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md), and let $\{V_\omega(i)\}_{i\in\mathbb Z^d}$ be [independent](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md) identically distributed real random variables with common Borel [probability law](../../../../Probability/foundations/probability-measures/is-probability-measure.md) $P_0$. There is a [measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md) set $\Omega_0\subseteq\Omega$ with $\mathbb P(\Omega_0)=1$ such that, for every $\omega\in\Omega_0$, every finite $\Lambda\subseteq\mathbb Z^d$, every family $\{q_i\}_{i\in\Lambda}$ with $q_i$ in the [support of $P_0$](support-of-the-single-site-distribution.md), and every $\varepsilon>0$, there is a sequence $(j_n)_{n\ge 1}$ in $\mathbb Z^d$ such that $\|j_n\|_2\to\infty$ and

$$
|q_i-V_\omega(i+j_n)|<\varepsilon
\qquad\text{for every }i\in\Lambda\text{ and every }n\ge 1.
$$

## Depends on

- [Support of the single-site distribution](support-of-the-single-site-distribution.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)

## Proof depends on

- [Support of the single-site distribution](support-of-the-single-site-distribution.md)
- [Second Borel–Cantelli lemma for independent measurable sets](../../../../Probability/foundations/borel-cantelli-lemmas/second-borel-cantelli-lemma/measure-limsup-eq-one.md)

## Sources

- W. Kirsch, *An invitation to random Schrödinger operators*, in M. Disertori et al., *Random Schrödinger operators*, Panoramas et Synthèses 25, Société Mathématique de France, Paris, 2008, pp. 1–119, §3.4, Proposition 3.8 and its proof. [Open copy, arXiv:0709.3707v1](https://arxiv.org/pdf/0709.3707v1).
