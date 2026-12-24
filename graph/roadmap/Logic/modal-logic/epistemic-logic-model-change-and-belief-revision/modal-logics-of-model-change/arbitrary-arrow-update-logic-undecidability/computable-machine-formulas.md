# Primitive recursive reductions of blank-tape halting and its complement to AAULC validity

Fix a finite ordered set of agents containing five distinct agents $a,\mathit{right},\mathit{left},\mathit{up},\mathit{down}$, and a countably infinite set of distinct atoms $p_0,p_1,\ldots$. Give the formulas of [arbitrary arrow update logic with common knowledge](../arrow-update-logic-and-arbitrary-arrow-update.md) (AAULC) a primitive recursive encoding into $\mathbb N$ with primitive recursive decoding. Let $V$ be the set of codes of formulas true at every world of every model, with common knowledge $C$ along paths of length zero or more.

Use the [numbered machine tables and normal-table halting set $H$](blank-tape-halting-reduction.md). In the [formula $\varphi_T$ of a machine](turing-machine-formula.md) with $q$ states, use $p_0,p_1,p_2$ for $\mathit{pos},\mathit{lpos},\mathit{rpos}$, respectively, $p_{3+j}$ for state $j$ (including $j=q$ for the extra void state), and $p_{4+q+i}$ for symbol $i$. Write $s_{\mathit{end}}$ for the atom of the end state. Order indexed Boolean combinations lexicographically, with right association, and fix the Boolean abbreviations and the tautology $\top$ once and for all. Put $\bot=\neg\top$.

There are total primitive recursive functions $F,G_+,G_- : \mathbb N \to \mathbb N$ with the following values, writing $\ulcorner\psi\urcorner$ for the code of $\psi$:

- For every machine table $T$ with code $t$, $F(t)=\ulcorner\varphi_T\urcorner$. On malformed inputs $F$ returns $\ulcorner\top\urcorner$.
- For every normal table $T$ with code $t$,

    $$
    G_+(t)=\ulcorner\varphi_T\to\neg C\neg s_{\mathit{end}}\urcorner,\qquad
    G_-(t)=\ulcorner\varphi_T\to C\neg s_{\mathit{end}}\urcorner.
    $$

    On all other inputs $G_+$ returns $\ulcorner\bot\urcorner$ and $G_-$ returns $\ulcorner\top\urcorner$.

For every $t\in\mathbb N$ these functions satisfy

$$
t\in H \iff G_+(t)\in V,\qquad t\notin H \iff G_-(t)\in V.
$$

## Depends on

- [Arrow update logic and arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md)
- [Numbered tables and blank-tape halting with a nonrecurring start state](blank-tape-halting-reduction.md)
- [The arbitrary arrow update formula with common knowledge of a Turing machine](turing-machine-formula.md)

## Proof depends on

- [Validity in arbitrary arrow update logic with common knowledge encodes halting and non-halting](validity-encodes-halting.md)

## Expansion

Primitive recursive coding of finite AAULC conjunctions and disjunctions when the index bounds, the test for inclusion and the codes of the constituent formulas are primitive recursive in the parameters and indices.

## Sources

The [machine formula](turing-machine-formula.md) supplies the syntax and common knowledge conventions, and the [blank-tape halting problem](blank-tape-halting-reduction.md) supplies the table coding and the definition of $H$. The primitive recursive maps and the two reductions on natural numbers are derived here.
