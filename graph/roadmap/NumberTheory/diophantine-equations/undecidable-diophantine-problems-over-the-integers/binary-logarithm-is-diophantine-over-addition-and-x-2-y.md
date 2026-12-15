# The integer binary logarithm is Diophantine definable over the positive integers with addition and x·2^y

The structure [$\widetilde{N}$](diophantine-problem-over-addition-and-x-2-y.md) has domain $\mathbb{N}_{>0}$, addition, the operation $(x,y)\mapsto x\cdot 2^y$, the order $\leq$ and the constant $1$.

For a specified domain $D\subseteq\mathbb{N}_{>0}^k$, a relation $R\subseteq D$ is *Diophantine definable* in $\widetilde{N}$ when a finite conjunction $S$ of atomic formulas over this structure satisfies

$$
R(a_1,\ldots,a_k)\ \Leftrightarrow\ \exists u_1,\ldots,u_n\in\mathbb{N}_{>0}\ S(a_1,\ldots,a_k,u_1,\ldots,u_n)
$$

for every $(a_1,\ldots,a_k)\in D$. The number $n$ of witnesses may be zero. A function is Diophantine definable when its graph is such a relation.

The integer binary logarithm has input domain $\mathbb{N}_{>1}$ and output domain $\mathbb{N}_{>0}$, so its graph uses $D=\mathbb{N}_{>1}\times\mathbb{N}_{>0}$. This includes output $1$ for inputs $2$ and $3$; input $1$ is excluded.

For a real number $a$, $\lfloor a\rfloor$ is the greatest integer less than or equal to $a$.

**Lemma.** The integer binary logarithm $\lfloor\log_2 x\rfloor$ for $x>1$ is Diophantine definable in $\widetilde{N}$.

## Depends on

- [The Diophantine problem over the positive integers with addition and x·2^y is undecidable](diophantine-problem-over-addition-and-x-2-y.md)

## Proof depends on

- [Strict order is Diophantine definable over the positive integers with addition and x·2^y](strict-order-is-diophantine-over-addition-and-x-2-y.md)

## Expansion

- Define Diophantine definability by existential systems of atomic formulas with positive-integer witnesses, using $\mathbb{N}_{>1}\times\mathbb{N}_{>0}$ as the domain of the logarithm graph (Rybalov, Section 2, definition preceding Lemma 2.3 and Lemma 2.6).
- Define Diophantine definability of a function by Diophantine definability of its graph (Rybalov, Section 2, definition preceding Lemma 2.3).
- Define the integer part $\lfloor a\rfloor$ of a real number $a$ (Rybalov, Section 2, paragraph preceding Lemma 2.6).

## Sources

- Alexander Rybalov, *On the Diophantine problem related to power circuits*, J. Groups Complex. Cryptol. 18 (2026), no. 1, https://doi.org/10.46298/jgcc.2026.18.1.17270; Section 2, Lemma 2.6; post-publication version arXiv:2601.00835v4, Section 2, Lemma 2.6.
