# Good numbers for a Turing machine

Let $X$ be a [recursively enumerable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md) language over the binary alphabet recognized by a Turing machine $M$, and let $h\colon\mathbb{N}\to\mathbb{N}$ be increasing. Write $|w|$ for the length of a binary word $w$ and $\operatorname{cost}_M(w)$ for its [minimal accepting time](accepting-computation-time.md), defined for $w\in X$. A real number $m$ is $h$-good for $M$ if, for every $w\in X$,

$$
|w|<m\ \Longrightarrow\ h(\operatorname{cost}_M(w))<m.
$$

## Depends on

- [Time of an accepted input](accepting-computation-time.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Sources

- A. Yu. Olshanskii, with an appendix by M. V. Sapir, "Groups with undecidable word problem and almost quadratic Dehn function", Journal of Topology 5 (2012), no. 4, 785–886, https://doi.org/10.1112/jtopol/jts020; arXiv:1104.1476v1, §14.
