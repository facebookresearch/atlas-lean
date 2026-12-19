# Information density

The information density of a joint law $P_{X,Y}$ is the logarithm of the ratio of the densities of $P_{X,Y}$ and of the product $P_X P_Y$ of its marginals, with values in $[-\infty, +\infty]$.

Let $\mathcal X$ and $\mathcal Y$ be measurable spaces and let $P_{X,Y}$ be a [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathcal X \times \mathcal Y$ with marginals $P_X$ on $\mathcal X$ and $P_Y$ on $\mathcal Y$; write $P_X P_Y$ for the product measure on $\mathcal X \times \mathcal Y$. Let $\mu$ be a σ-finite measure on $\mathcal X \times \mathcal Y$ with $P_{X,Y} \ll \mu$ and $P_X P_Y \ll \mu$, such as $\mu = P_{X,Y} + P_X P_Y$, and let $f$ and $\bar f$ be Radon–Nikodym derivatives of $P_{X,Y}$ and of $P_X P_Y$ with respect to $\mu$: measurable functions $\mathcal X \times \mathcal Y \to [0, \infty)$ with $P_{X,Y}(E) = \int_E f \, d\mu$ and $(P_X P_Y)(E) = \int_E \bar f \, d\mu$ for every measurable set $E \subseteq \mathcal X \times \mathcal Y$. Fix a base $b > 1$, and write $\log$ for the logarithm to base $b$ and $\exp(t) = b^t$, with $\exp(-\infty) = 0$ and $\exp(+\infty) = +\infty$.

The information density of $P_{X,Y}$, for these choices of $\mu$, $f$ and $\bar f$, is the function $i = i_{P_{X,Y}} : \mathcal X \times \mathcal Y \to [-\infty, +\infty]$ given by

$$i(x; y) = \begin{cases} \log \dfrac{f(x, y)}{\bar f(x, y)}, & f(x, y) > 0 \text{ and } \bar f(x, y) > 0, \\ +\infty, & f(x, y) > 0 \text{ and } \bar f(x, y) = 0, \\ -\infty, & f(x, y) = 0 \text{ and } \bar f(x, y) > 0, \\ 0, & f(x, y) = \bar f(x, y) = 0. \end{cases}$$

For random elements $X$ of $\mathcal X$ and $Y$ of $\mathcal Y$, $i(X; Y)$ denotes the random variable $i(X, Y)$.

The page assumes that $\mu$ is σ-finite.

## Remarks

The source's claims beyond the statement above. The book notes that in the usual case $P_{X,Y} \ll P_X P_Y$ the information density reduces to $\log \frac{dP_{X,Y}}{dP_X P_Y}(x, y)$, with $\log 0 = -\infty$ (Section 18.1, p. 351 of the copy read); its Proposition 18.2 says that $\mathbb E[i(X; Y)]$ is always defined, nonnegative and possibly infinite, and equals the mutual information $I(X; Y)$ (p. 351); and a footnote adds that machine learning, natural language processing in particular, also calls the information density pointwise mutual information (PMI) (footnote 1, p. 351). The lecture notes define the information density of a joint distribution $P_{X,Y}$ through the conditional laws, as $i_{P_{XY}}(x; y) = \log \frac{P_{Y \mid X}(y \mid x)}{P_Y(y)} = \log \frac{dP_{Y \mid X = x}(y)}{dP_Y(y)}$, taking the value $+\infty$ at the points $y$ of the singular set on which $P_{Y \mid X = x}$ fails to be absolutely continuous with respect to $P_Y$, and the value $-\infty$ where the density $dP_{Y \mid X = x} / dP_Y$ vanishes (Definition 15.1, (15.1), p. 154). Polyanskiy, Poor and Verdú define the information density of a joint distribution $P_{XY}$ on $\mathsf A \times \mathsf B$ as $i(x; y) = \log \frac{dP_{XY}}{d(P_X \times P_Y)}(x, y)$ and also write it as $\log \frac{dP_{Y \mid X = x}}{dP_Y}(y)$ (Section II-A, (3) and (4), p. 4 of the copy read).

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [σ-finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 18.1, Definition 18.1, Proposition 18.2 and footnote 1, p. 351; the function $\operatorname{Log}$, (2.10), p. 25; notation, p. 1.
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Section 15.1, Definition 15.1 and (15.1), p. 154.
- Y. Polyanskiy, H. V. Poor and S. Verdú, Channel coding rate in the finite blocklength regime, *IEEE Transactions on Information Theory* 56(5) (2010) 2307–2359, [doi:10.1109/TIT.2010.2043769](https://doi.org/10.1109/TIT.2010.2043769); read in the authors' copy dated 14 October 2010, <https://people.lids.mit.edu/yp/homepage/data/finite_block.pdf>, with its page numbers: Section II-A, equations (3) and (4), p. 4.
