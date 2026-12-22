# Weighted quadratic variation of a continuous path

Let $0<u\le\infty$ and let $x:[0,u)\to\mathbb R$ be continuous. For each $n$ let $\pi_n$ be a sequence
$0=s_0<s_1<\cdots$ tending to infinity, and write $s^+$ for the successor of $s$ in $\pi_n$.
Assume $\sup_{s\in\pi_n}(s^+-s)\to 0$ as $n\to\infty$. For $s\in\pi_n$ with $s<t<u$ put
$\Delta_s^n x(t)=x(\min\{s^+,t\})-x(s)$.

Suppose the quadratic variation along these partitions exists as a continuous function $Q:[0,u)\to\mathbb R$:

$$
Q(t)=\lim_{n\to\infty}\sum_{s\in\pi_n,\ s<t}\bigl(\Delta_s^n x(t)\bigr)^2,\qquad 0\le t<u.
$$

Then for every continuous $g:[0,u)\to\mathbb R$ and every $t\in[0,u)$,

$$
\lim_{n\to\infty}\sum_{s\in\pi_n,\ s<t}g(s)\bigl(\Delta_s^n x(t)\bigr)^2
=\int_{(0,t]}g(s)\,dQ(s).
$$

Here $Q$ is nondecreasing and $dQ$ is its Stieltjes measure, assigning mass $Q(b)-Q(a)$ to
$(a,b]$ for $0\le a<b<u$. At $t=0$ the sums are empty and the integral is zero.

## Depends on

- [The Borel measure induced by a monotone right-continuous function](../../../MeasureTheory/measures/regular-measures/the-measure-associated-to-a-stieltjes-function/the-borel-measure-induced-by-a-monotone-right-co.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Continuity on a compact uniform space implies uniform continuity](../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Convergence in distribution through bounded continuous functions](../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

## Sources

- A. Eberle, [*Introduction to Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/IntroStoAn1516/IntroStochAnalysis2015.pdf), University of Bonn lecture notes, February 23, 2016, §5.1, p. 154 (partitions), §6.1, p. 185 (Stieltjes measure), and §6.2, p. 191 (quadratic variation) and Lemma 6.3, (6.2.1), pp. 193–194.
