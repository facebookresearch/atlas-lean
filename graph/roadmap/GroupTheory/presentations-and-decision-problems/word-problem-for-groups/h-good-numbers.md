# Good numbers for a Turing machine

The data are a Turing machine $M$ with binary inputs, accepting the [recursively enumerable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md) set $X\subseteq\{0,1\}^*$, and an increasing function $h\colon\mathbb{N}\to\mathbb{N}$, the growth test. The [accepting time](accepting-computation-time.md) of $w\in X$ is $\operatorname{cost}_M(w)$, and its length is $|w|$. A real number $m$ passes the test, and is called $h$-good for $M$, if every word of $X$ shorter than $m$ is accepted quickly enough compared with $m$: for all $w\in X$,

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
