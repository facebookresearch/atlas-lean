# Shannon's achievability bound

For every input law $P_X$, every number $M$ of messages and every $\tau > 0$, some code with $M$ messages has average error probability at most $\mathbb P[i(X; Y) \le \log M + \tau] + \exp(-\tau)$.

Let $\mathcal X$ and $\mathcal Y$ be measurable spaces, let $P_{Y \mid X}$ be a Markov kernel from $\mathcal X$ to $\mathcal Y$ and let $P_X$ be a probability measure on $\mathcal X$. Let $P_{X,Y}$ be the joint law on $\mathcal X \times \mathcal Y$, with $P_{X,Y}(A \times B) = \int_A P_{Y \mid X}(B \mid x) \, P_X(dx)$ for measurable $A \subseteq \mathcal X$ and $B \subseteq \mathcal Y$, let $i$ be an [information density](information-density.md) of $P_{X,Y}$, with $\log$ and $\exp$ to its base $b > 1$, and let $(X, Y)$ be a random pair with law $P_{X,Y}$. Then for every integer $M \ge 1$ and every real $\tau > 0$ there is an [$(M, \varepsilon)$-code](m-epsilon-code.md) for $P_{Y \mid X}$ with

$$\varepsilon = \mathbb P[i(X; Y) \le \log M + \tau] + \exp(-\tau),$$

that is, an $M$-code for $P_{Y \mid X}$ whose average error probability is at most $\mathbb P[i(X; Y) \le \log M + \tau] + \exp(-\tau)$.

## Remarks

The source, paraphrased: for a channel $P_{Y \mid X}$ and an arbitrary input distribution $P_X$, for every $\tau > 0$ there is an $(M, \epsilon)$-code with $\epsilon \le \mathbb P[i(X; Y) \le \log M + \tau] + \exp(-\tau)$ (Theorem 18.5, (18.9), p. 354 of the copy read). The lecture notes state: "Theorem 15.1 (Shannon's achievability bound). For a given $P_{Y \mid X}$, $\forall P_X$, $\forall \tau > 0$, $\exists (M, \epsilon)$-code with $\epsilon \le \mathbb P[i(X; Y) \le \log M + \tau] + \exp(-\tau)$" (p. 156). Neither quantifies $M$; the page states the bound for every integer $M \ge 1$.

The source's claims beyond the statement above. Polyanskiy, Poor and Verdú state the bound in another form: "Theorem 2 (Shannon): For any distribution $P_X$, and any $\beta > 0$, there exists an $(M, \epsilon)$ code (average probability of error) such that $\epsilon \le \frac{M - 1}{\beta} + \mathbb P[i(X; Y) \le \log \beta]$" (Section II-A, p. 5 of the copy read).

## Depends on

- [Information density](information-density.md)
- [Code with $M$ messages and average error probability at most $\varepsilon$](m-epsilon-code.md)

## Proof depends on

- [Sent and unsent codewords of a random codebook](sent-and-unsent-codewords-of-a-random-codebook.md)
- [Tails of the information density](tails-of-the-information-density.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [First moment method: a point at most the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/exists-le-lintegral.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 18.2, Theorem 18.5, (18.9), p. 354, and its proof, pp. 354–355.
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Section 15.2, Theorem 15.1 and its proof, p. 156.
- Y. Polyanskiy, H. V. Poor and S. Verdú, Channel coding rate in the finite blocklength regime, *IEEE Transactions on Information Theory* 56(5) (2010) 2307–2359, [doi:10.1109/TIT.2010.2043769](https://doi.org/10.1109/TIT.2010.2043769); read in the authors' copy dated 14 October 2010, <https://people.lids.mit.edu/yp/homepage/data/finite_block.pdf>, with its page numbers: Section II-A, Theorem 2, p. 5.
