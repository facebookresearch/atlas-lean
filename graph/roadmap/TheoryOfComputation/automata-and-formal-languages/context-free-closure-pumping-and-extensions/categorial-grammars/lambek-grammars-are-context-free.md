# Lambek grammars generate only context-free languages

Let $T$ be a finite alphabet. A *Lambek grammar* consists of a distinguished Lambek type $D$ and a map $f$ assigning each $t\in T$ a finite set $f(t)$ of Lambek types. Its language $L(T,D,f)$ consists of the nonempty words $t_1\cdots t_n$ for which there are $B_i\in f(t_i)$ such that $B_1\cdots B_n\to D$ is derivable in the Lambek calculus. For every Lambek grammar, there is a context-free grammar generating exactly $L(T,D,f)$.

More precisely, let $m$ be the maximum [type length](bounded-cut-calculi.md) of $D$ and all types assigned by $f$, and let $W$ be the finite set of types of length at most $m$ over the primitive types occurring in the grammar. Take $W$ as the nonterminal alphabet, $D$ as the start symbol, and the rules

$$
\begin{aligned}
B&\Rightarrow t &&(B\in f(t)),\\
A&\Rightarrow BC &&(B\,C\to A\text{ is Lambek-derivable}),\\
A&\Rightarrow B &&(B\to A\text{ is Lambek-derivable}),
\end{aligned}
$$

where $A,B,C\in W$. This finite context-free grammar has language $L(T,D,f)$.

## Depends on

- [Type length and the bounded cut calculi](bounded-cut-calculi.md)
- [Types of the Lambek calculus](../../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/ltype.md)
- [Derivability in the Lambek calculus](../../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/derivable.md)
- [Context-free languages](../../context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)

## Proof depends on

- [Bounded Lambek derivations reduce to binary cuts](bounded-binary-cut-decomposition.md)
- [Binary-cut derivations can use axioms as left premises](left-axiom-cut-normalization.md)

## Proof sketch

If $t_1\cdots t_n\in L(T,D,f)$, choose $B_i\in f(t_i)$ with $B_1\cdots B_n\to D$ derivable. Bounded binary-cut reduction and left-axiom normalization give an $L\mathrm{cut}^{-}_m$ derivation. Induction on that derivation, reading each binary or unary axiom backwards as one of the displayed context-free rules, derives $B_1\cdots B_n$ from $D$, and the lexical rules then derive $t_1\cdots t_n$.

Conversely, extend $f$ to nonterminals by $f(B)=\{B\}$. Induction on a context-free rewriting from $D$ shows that every resulting sentential form $X_1\cdots X_n$ has choices $B_i\in f(X_i)$ with $L\mathrm{cut}^{-}_m\vdash B_1\cdots B_n\to D$. A terminal sentential form therefore belongs to $L(T,D,f)$.

## Sources

- M. Pentus, "Lambek grammars are context free", in *Proceedings of the Eighth Annual IEEE Symposium on Logic in Computer Science (LICS 1993)*, IEEE, 1993, 429–433, [doi:10.1109/LICS.1993.287565](https://doi.org/10.1109/LICS.1993.287565). Section 1.2 for the grammar definitions, p. 430; Section 2, Theorem 2 and its proof, pp. 430–431.
