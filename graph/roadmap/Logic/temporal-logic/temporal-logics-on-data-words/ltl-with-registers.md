# LTL with registers

Formulae of $\mathrm{LTL}^{\downarrow,\Sigma}$, where $\Sigma$ is a finite alphabet, are given by

$$
\varphi ::= a \mid {\uparrow_r} \mid \neg\varphi \mid \varphi\wedge\varphi \mid \varphi\mathrel{\mathsf U}\varphi \mid \mathsf X\varphi \mid {\downarrow_r}\varphi
$$

where $a\in\Sigma$ and $r$ ranges over the positive integers. Here $\mathsf X$ is next and $\mathrel{\mathsf U}$ is until. We write $\mathrm{LTL}^{\downarrow}$ for LTL with registers over some unspecified finite alphabet.

An occurrence of ${\uparrow_r}$ within the scope of some freeze quantifier ${\downarrow_r}$ is bound by it; otherwise it is free. A sentence is a formula with no free occurrence of any ${\uparrow_r}$. Given a natural number $n>0$, we write $\mathrm{LTL}^{\downarrow,\Sigma}_n$ for the restriction of $\mathrm{LTL}^{\downarrow,\Sigma}$ to registers in $\{1,\dots,n\}$.

Models are data words. A data word $w$ over $\Sigma$ is a non-empty finite or infinite word over $\Sigma$ together with an [equivalence relation](../../../Order/ordered-sets/equivalence-relation.md) $\sim^w$ on its indices. We write $|w|$ for the length of $w$ and $w(i)$ for its letters, where $0\le i<|w|$.

A register valuation $v$ for $w$ is a finite partial map from the positive integers to the indices of $w$. Whenever $v(r)$ is undefined, the formula ${\uparrow_r}$ is interpreted as false. For $0\le i<|w|$, the satisfaction relation is defined by the following clauses, with the usual semantics for negation and conjunction: $w,i\models_v a$ holds if and only if $w(i)=a$; $w,i\models_v{\uparrow_r}$ holds if and only if $r$ is in the domain of $v$ and $v(r)\sim^w i$; $w,i\models_v\mathsf X\varphi$ holds if and only if $i+1<|w|$ and $w,i+1\models_v\varphi$ holds; $w,i\models_v\varphi_1\mathrel{\mathsf U}\varphi_2$ holds if and only if for some $j$ with $i\le j<|w|$, $w,j\models_v\varphi_2$ holds and for all $j'$ with $i\le j'<j$, $w,j'\models_v\varphi_1$ holds; $w,i\models_v{\downarrow_r}\varphi$ holds if and only if $w,i\models_{v[r\mapsto i]}\varphi$ holds, where $v[r\mapsto i]$ is the register valuation equal to $v$ except that $r$ maps to $i$. The subscript $v$ is omitted when sentences are involved. Standard abbreviations are used for the remaining temporal operators, including always and eventually, and for disjunction, implication, truth and falsity ($\vee$, $\Rightarrow$, $\top$, $\perp$).

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Demri, R. Lazić and A. Sangnier, "Model checking memoryful linear-time logics over one-counter automata", *Theoretical Computer Science* 411(22–24), pp. 2298–2316, 2010, doi:[10.1016/j.tcs.2010.02.021](https://doi.org/10.1016/j.tcs.2010.02.021); read in arXiv:0810.5517v2 ([arXiv](https://arxiv.org/abs/0810.5517v2)), whose numbering is used: §2.2 (LTL with registers).
