# Condition (R) for an operator of a Boolean algebra with operators

Let $A$ be a Boolean algebra with operators and $\Diamond_i$ one of its operators. For $a,b\in A$ write $a\ll b$ when $a\ne\bot$ and $a\le b$. The operator $\Diamond_i$ satisfies *condition (R)* when, for all $a,b\in A$ with $a\wedge\Diamond_i b\ne\bot$, there is $c\ll b$ such that $a\wedge\Diamond_i d\ne\bot$ for every $d\ll c$:

$$
\forall a\,\forall b\,\bigl(a\wedge\Diamond_i b\ne\bot\;\Longrightarrow\;
\exists c\,(c\ne\bot\land c\le b\land
\forall d\,((d\ne\bot\land d\le c)\Longrightarrow a\wedge\Diamond_i d\ne\bot))\bigr).
$$

## Depends on

- [Boolean algebra with unary modal operators](../boolean-algebra-with-unary-operators.md)

## Proof depends on

None.

## Sources

- W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness", *The Review of Symbolic Logic* 12(3), 487–535 (2019), <https://doi.org/10.1017/S1755020317000259>. Locators are to the authors’ copy dated June 15, 2019, <https://arxiv.org/abs/1809.07542v2>: §4, p. 15, which introduces the abbreviation $a\ll b$ and states condition (R) for the operator of a Boolean algebra with operators; Remark 3.4, p. 13, explains how such properties are read when an algebra has several operators, one operator at a time.
