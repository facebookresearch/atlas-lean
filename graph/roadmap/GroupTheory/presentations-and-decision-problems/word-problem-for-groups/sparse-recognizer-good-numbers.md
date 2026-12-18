# A non-recursive language with infinitely many good numbers

There exist a Turing machine $M_0$ and a [recursively enumerable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md), non-[recursive](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) language $X$ over the binary alphabet recognized by $M_0$ such that, for every real $\alpha>0$, there are infinitely many real numbers $m$ for which every $w\in X$ satisfies

$$
|w|<m\ \Longrightarrow\ 2^{\,2^{\alpha\operatorname{cost}_{M_0}(w)}}<m.
$$

Here $|w|$ denotes the length of $w$, and $\operatorname{cost}_{M_0}(w)$ is its [minimal accepting time](accepting-computation-time.md).

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Time of an accepted input](accepting-computation-time.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Good numbers for a Turing machine](h-good-numbers.md)

## Expansion

- Prove that there is a recursive enumeration of all Turing machines (used without proof in Sapir, appendix to arXiv:1104.1476v1, proof of Theorem 14.1, citing Mal'cev).
- Prove that there is a polynomial $F(a,b,x_1,\dots,x_s)$ with integer coefficients such that $a$ is recognized by the Turing machine numbered $b$ in some recursive enumeration of all Turing machines if and only if $F(a,b,x_1,\dots,x_s)=0$ for some natural numbers $x_1,\dots,x_s$ (used without proof in Sapir, appendix to arXiv:1104.1476v1, proof of Theorem 14.1, citing Matiyasevich).

## Sources

- A. Yu. Olshanskii, with an appendix by M. V. Sapir, "Groups with undecidable word problem and almost quadratic Dehn function", Journal of Topology 5 (2012), no. 4, 785–886, https://doi.org/10.1112/jtopol/jts020; arXiv:1104.1476v1, §14, Theorem 14.1 and its proof.
