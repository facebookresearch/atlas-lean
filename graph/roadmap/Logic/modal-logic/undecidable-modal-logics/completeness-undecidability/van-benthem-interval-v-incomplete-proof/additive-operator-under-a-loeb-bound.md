# A completely additive operator under a Löb-type bound

Let $A$ be a Boolean algebra with operators, and let $\langle 0\rangle,\langle 1\rangle\colon A\to A$ be operators on $A$: maps preserving finite joins, including the empty join $\bot$, which need not be operators of the signature. Write $[k]x=\neg\langle k\rangle\neg x$ for their duals. Let $a\in A$, and suppose that

- $\langle 1\rangle$ is completely additive: for every subset $X\subseteq A$ whose join exists in $A$, the set $\{\langle 1\rangle x : x\in X\}$ has a join and $\langle 1\rangle\bigvee X=\bigvee\{\langle 1\rangle x : x\in X\}$; and
- $a\le[1]\bigl([0]([0]x\to x)\to x\bigr)$ for every $x\in A$.

Then $a\le[1]\bot$.

## Depends on

- [Boolean algebra with unary modal operators](../boolean-algebra-with-unary-operators.md)
- [Completely additive Boolean algebra with operators](../completely-additive-bao.md)

## Proof depends on

- [Complete additivity implies condition (R)](../v-bao-first-order-proof/complete-additivity-implies-condition-r.md)
- [Condition (R) for an operator of a Boolean algebra with operators](../v-bao-first-order-proof/condition-r.md)

## Sources

- W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness", *The Review of Symbolic Logic* 12(3), 487–535 (2019), <https://doi.org/10.1017/S1755020317000259>. Locators are to the authors’ copy dated June 15, 2019, <https://arxiv.org/abs/1809.07542v2>: §5, Theorem 5.1, p. 18, for operators that need not be in the signature; its proof applies condition (R), through Theorem 4.3, to $\langle 1\rangle$ with $b=\top$.
