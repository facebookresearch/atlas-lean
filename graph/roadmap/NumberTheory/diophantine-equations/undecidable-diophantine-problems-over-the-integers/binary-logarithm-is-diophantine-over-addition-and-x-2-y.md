# The integer binary logarithm is Diophantine definable over the positive integers with addition and x·2^y

The structure $\widetilde{N}$ has domain $\mathbb{N}_{>0}$, addition, the operation $(x,y)\mapsto x\cdot 2^y$, the order $\leq$ and the constant $1$.

For a specified domain $D\subseteq\mathbb{N}_{>0}^k$, a relation $R\subseteq D$ is *Diophantine definable* in $\widetilde{N}$ when a finite conjunction $S$ of atomic formulas over this structure satisfies

$$
R(a_1,\ldots,a_k)\ \Leftrightarrow\ \exists u_1,\ldots,u_n\in\mathbb{N}_{>0}\ S(a_1,\ldots,a_k,u_1,\ldots,u_n)
$$

for every $(a_1,\ldots,a_k)\in D$. A function is Diophantine definable when its graph is such a relation.

The integer binary logarithm has input domain $\mathbb{N}_{>1}$ and output domain $\mathbb{N}_{>0}$; its graph uses $D=\mathbb{N}_{>1}\times\mathbb{N}_{>0}$.

For a real number $a$, $\lfloor a\rfloor$ is the greatest integer less than or equal to $a$.

The integer binary logarithm $\lfloor\log_2 x\rfloor$ for $x>1$ is Diophantine definable in $\widetilde{N}$.

## Depends on

None.

## Proof depends on

- [Strict order is Diophantine definable over the positive integers with addition and x·2^y](strict-order-is-diophantine-over-addition-and-x-2-y.md)

## Sources

- Alexander Rybalov, *On the Diophantine problem related to power circuits*, J. Groups Complex. Cryptol. 18 (2026), no. 1, https://doi.org/10.46298/jgcc.2026.18.1.17270; Section 2, Lemma 2.6; post-publication version arXiv:2601.00835v4, Section 2, Lemma 2.6.
