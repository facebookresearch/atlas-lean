# Squaring is Diophantine definable over the positive integers with addition and x·2^y

The structure [$\widetilde{N}$](diophantine-problem-over-addition-and-x-2-y.md) has domain $\mathbb{N}_{>0}$, addition, the operation $(x,y)\mapsto x\cdot 2^y$, the order $\leq$ and the constant $1$.

A relation $R\subseteq\mathbb{N}_{>1}^k$ is *Diophantine definable* in $\widetilde{N}$ when a finite conjunction $S$ of atomic formulas over this structure satisfies

$$
R(a_1,\ldots,a_k)\ \Leftrightarrow\ \exists u_1,\ldots,u_n\in\mathbb{N}_{>0}\ S(a_1,\ldots,a_k,u_1,\ldots,u_n)
$$

for every $(a_1,\ldots,a_k)\in\mathbb{N}_{>1}^k$. The number $n$ of witnesses may be zero.

A function $f:\mathbb{N}_{>1}^k\to\mathbb{N}_{>1}$ is *Diophantine definable* in $\widetilde{N}$ when its graph is a Diophantine definable relation.

**Lemma.** The function $sq(x)=x^2$ for $x>1$ is Diophantine definable in $\widetilde{N}$.

## Depends on

- [The Diophantine problem over the positive integers with addition and x·2^y is undecidable](diophantine-problem-over-addition-and-x-2-y.md)

## Proof depends on

- [Divisibility is Diophantine definable over the positive integers with addition and x·2^y](divisibility-is-diophantine-over-addition-and-x-2-y.md)
- [The integer binary logarithm is Diophantine definable over the positive integers with addition and x·2^y](binary-logarithm-is-diophantine-over-addition-and-x-2-y.md)

## Expansion

- Define Diophantine definability of a relation in $\widetilde{N}$, with free arguments greater than $1$ and positive-integer witnesses (Rybalov, Section 2, definition preceding Lemma 2.3).
- Define Diophantine definability of a function by Diophantine definability of its graph (Rybalov, Section 2, definition preceding Lemma 2.3).

## Sources

- Alexander Rybalov, *On the Diophantine problem related to power circuits*, J. Groups Complex. Cryptol. 18 (2026), no. 1, https://doi.org/10.46298/jgcc.2026.18.1.17270; Section 2, Lemma 2.7; post-publication version arXiv:2601.00835v4, Section 2, Lemma 2.7.
