# Dependence-testing bound

For every input law $P_X$ and every number $M \ge 2$ of messages, some code with $M$ messages has average error probability at most $\mathbb E[\exp(-(i(X; Y) - \log \frac{M - 1}{2})^{+})]$.

Let $\mathcal X$ and $\mathcal Y$ be measurable spaces, let $P_{Y \mid X}$ be a Markov kernel from $\mathcal X$ to $\mathcal Y$ and let $P_X$ be a probability measure on $\mathcal X$. Let $P_{X,Y}$ be the joint law on $\mathcal X \times \mathcal Y$, with $P_{X,Y}(A \times B) = \int_A P_{Y \mid X}(B \mid x) \, P_X(dx)$ for measurable $A \subseteq \mathcal X$ and $B \subseteq \mathcal Y$, let $i$ be an [information density](information-density.md) of $P_{X,Y}$, with $\log$ and $\exp$ to its base $b > 1$, and let $(X, Y)$ be a random pair with law $P_{X,Y}$. Write $a^{+} = \max(a, 0)$ for $a \in [-\infty, +\infty]$, and $\exp(-(+\infty)) = 0$. Then for every integer $M \ge 2$ there is an [$(M, \varepsilon)$-code](m-epsilon-code.md) for $P_{Y \mid X}$ with

$$\varepsilon = \mathbb E\Big[\exp\Big(-\Big(i(X; Y) - \log \frac{M - 1}{2}\Big)^{+}\Big)\Big],$$

that is, an $M$-code for $P_{Y \mid X}$ whose average error probability is at most this expectation.

The page assumes $M \ge 2$.

## Remarks

The source, paraphrased: for a channel $P_{Y \mid X}$ and an arbitrary input distribution $P_X$ there is an $(M, \epsilon)$-code with $\epsilon \le \mathbb E[\exp(-(i(X; Y) - \log \frac{M - 1}{2})^{+})]$, where $x^{+} = \max(x, 0)$ (Theorem 18.6, (18.11), p. 356 of the copy read; the statement also quantifies over $\tau > 0$, which does not occur in the bound). Polyanskiy, Poor and Verdú state: "Theorem 17: (DT bound) For any distribution $P_X$ on $A$, there exists a code with $M$ codewords and average probability of error not exceeding $\epsilon \le \mathbb E\big[\exp\big\{-\big[i(X; Y) - \log \frac{M - 1}{2}\big]^{+}\big\}\big]$" (Section III-C, (67), p. 15 of the copy read). The lecture notes state: "Theorem 15.2 (DT bound). $\forall P_X$, $\exists (M, \epsilon)$-code with $\epsilon \le \mathbb E\big[\exp\big\{-\big(i(X; Y) - \log \frac{M - 1}{2}\big)^{+}\big\}\big]$ where $x^{+} \triangleq \max(x, 0)$" (p. 157). The sources do not restrict $M$; the page adds the assumption $M \ge 2$, under which $\log \frac{M - 1}{2}$ is a real number.

The source's claims beyond the statement above. Polyanskiy, Poor and Verdú: "Theorem 17 is, in fact, equivalent to the following result. Theorem 18: For any distribution $P_X$ on $A$, there exists a code with $M$ codewords and average probability of error not exceeding $\epsilon \le \mathbb P\big[i(X; Y) \le \log \frac{M - 1}{2}\big] + \frac{M - 1}{2} \mathbb P\big[i(X; \bar Y) > \log \frac{M - 1}{2}\big]$ where $P_{XY\bar Y}(a, b, c) = P_X(a) P_{Y \mid X}(b \mid a) P_Y(c)$" (p. 16), and "We refer to the bound in Theorems 17 and 18 as the dependence testing bound because the right side of (70) is equal to $\frac{M + 1}{2}$ times the Bayesian minimal error probability of a binary hypothesis test of dependence" (Remark 5, pp. 17–18). The book, paraphrased: the right side of (18.11) is $\frac{M + 1}{2}$ times the least error probability of the Bayesian test of $P_{X,Y}$ against $P_X P_Y$ with prior probabilities $\frac{2}{M + 1}$ and $\frac{M - 1}{M + 1}$ (Remark 18.3, p. 357).

## Depends on

- [Information density](information-density.md)
- [Code with $M$ messages and average error probability at most $\varepsilon$](m-epsilon-code.md)

## Proof depends on

- [Sent and unsent codewords of a random codebook](sent-and-unsent-codewords-of-a-random-codebook.md)
- [Change of measure for the information density](change-of-measure-for-the-information-density.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [First moment method: a point at most the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/exists-le-lintegral.md)

## Sources

- Y. Polyanskiy, H. V. Poor and S. Verdú, Channel coding rate in the finite blocklength regime, *IEEE Transactions on Information Theory* 56(5) (2010) 2307–2359, [doi:10.1109/TIT.2010.2043769](https://doi.org/10.1109/TIT.2010.2043769); read in the authors' copy dated 14 October 2010, <https://people.lids.mit.edu/yp/homepage/data/finite_block.pdf>, with its page numbers: Section III-C, Theorem 17, (67), p. 15, Theorem 18 and its proof, pp. 16–17.
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 18.3, Theorem 18.6, (18.11), and its proof, pp. 356–357.
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Section 15.3, Theorem 15.2 and its proof, pp. 157–158.
