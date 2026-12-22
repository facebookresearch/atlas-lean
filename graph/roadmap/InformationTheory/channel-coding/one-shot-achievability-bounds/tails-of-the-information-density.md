# Tails of the information density

The information density exceeds $t$ with probability at most $\exp(-t)$ when its two arguments are independent: for $P_X$-almost every input $x$ under the output law $P_Y$, and for an independent input drawn from $P_X$.

Let $\mathcal X$ and $\mathcal Y$ be measurable spaces, let $P_{Y \mid X}$ be a Markov kernel from $\mathcal X$ to $\mathcal Y$ and let $P_X$ be a probability measure on $\mathcal X$. Let $P_{X,Y}$ be the joint law on $\mathcal X \times \mathcal Y$, with $P_{X,Y}(A \times B) = \int_A P_{Y \mid X}(B \mid x) \, P_X(dx)$ for measurable $A \subseteq \mathcal X$ and $B \subseteq \mathcal Y$, let $P_Y$ be its marginal on $\mathcal Y$, and let $i$ be an [information density](information-density.md) of $P_{X,Y}$, with $\exp$ to its base $b > 1$. Let $\bar X$ and $Y$ be independent random elements of $\mathcal X$ and $\mathcal Y$ with laws $P_X$ and $P_Y$, and let $t$ be a real number. Then for $P_X$-almost every $x \in \mathcal X$,

$$\mathbb P[i(x; Y) > t] \le \exp(-t),$$

and

$$\mathbb P[i(\bar X; Y) > t] \le \exp(-t).$$

## Remarks

The source's claims beyond the statement above. The book remarks that it has used this estimate several times before, in its part on hypothesis testing in the form $Q\big[\log \frac{dP}{dQ} \ge t\big] \le \exp(-t)$ of Corollary 14.12 (Remark 18.1, (18.7), p. 353 of the copy read).

## Depends on

- [Information density](information-density.md)

## Proof depends on

- [Conditional change of measure for the information density](conditional-change-of-measure-for-the-information-density.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 18.1, Corollary 18.4, (18.5) and (18.6), its proof and Remark 18.1, p. 353.
