# Discrepancy of a sign function

The discrepancy of a $\pm 1$ function under a distribution is the largest absolute signed measure of a rectangle, and its discrepancy is the least of these over all distributions.

Let $X$ and $Y$ be finite nonempty sets and $f : X \times Y \to \{-1, 1\}$. A *rectangle* is a set $A \times B$ with $A \subseteq X$ and $B \subseteq Y$. For a probability distribution $\mu$ on $X \times Y$, the *discrepancy* of $f$ with respect to $\mu$ is

$$
\mathrm{disc}_\mu(f) = \max_{R} \Big| \sum_{(x, y) \in R} \mu(x, y)\, f(x, y) \Big| ,
$$

the maximum over rectangles $R$, and the *discrepancy* of $f$ is $\mathrm{disc}(f) = \min_\mu \mathrm{disc}_\mu(f)$.

## Related topics

- [Uniform Discrepancy](../uniform-discrepancy.md): the absolute signed mass of one set of pairs under uniform inputs, for a single set rather than the maximum over rectangles.

## Sources

- S. Lovett, "Communication is bounded by root of rank", *Journal of the ACM* 63(1):1:1–1:9, 2016, [https://doi.org/10.1145/2724704](https://doi.org/10.1145/2724704); read in arXiv:1306.1877v2, whose numbering is used here: Section 1.1 and Section 2 (the definition of discrepancy).
