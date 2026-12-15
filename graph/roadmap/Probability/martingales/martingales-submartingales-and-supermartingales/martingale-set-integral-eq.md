# Set integrals of a martingale agree at comparable times

Let $\Omega$ be a set with a σ-algebra $m_0$ and a measure $\mu$, let $\iota$ be a preordered set, and let $(\mathcal F_i)_{i \in \iota}$ be a filtration on $\Omega$, a family of σ-algebras $\mathcal F_i \subseteq m_0$ with $\mathcal F_i \subseteq \mathcal F_j$ whenever $i \le j$, such that for every $i$ the measure $\mu$, taken on the smaller σ-algebra $\mathcal F_i$, is σ-finite. Let $E$ be a complete real normed vector space, and let $f = (f_i)_{i \in \iota}$ be a family of functions $f_i \colon \Omega \to E$ that is a martingale with respect to $(\mathcal F_i)$ and $\mu$: each $f_i$ is strongly measurable with respect to $\mathcal F_i$, and for $i \le j$ the conditional expectation $\mu[f_j \mid \mathcal F_i]$ equals $f_i$ $\mu$-almost everywhere, where the conditional expectation of a function that is not $\mu$-integrable is $0$. Then for all $i \le j$ in $\iota$ and every set $s \in \mathcal F_i$,

$$\int_s f_i \, d\mu = \int_s f_j \, d\mu,$$

where the integrals are [Bochner integrals](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) for the restriction of $\mu$ to $s$, the integral of a function that is not integrable being $0$.
