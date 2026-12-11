# Signed tableaux for sentential identity

In the labelled tableau $T_{\mathrm{SCI}}$, labels name denotations, not worlds. Their signs record designation. Two positive labels may name different things: that is precisely the information a classical tableau would lose.

**Rules used below.** Write $a^+:A$ for a designated denotation of $A$ and $a^-:A$ for a non-designated one. Start a satisfiability test with a positive root. In each decomposition give **each child occurrence a fresh label**, even when its formula has occurred before. Suppressing label names momentarily, the choices of operand signs are:

| Principal formula | Alternatives on a branch |
| --- | --- |
| $+\neg A$ or $-\neg A$ | Put $A$ on it with the opposite sign. |
| $+(A\to B)$ | Choose $(--),(-+)$ or $(++)$ for $(A,B)$. |
| $-(A\to B)$ | Put $(+-)$ on it. |
| $+(A\equiv B)$ | Choose $(++)$ or $(--)$; equate the two operand labels. |
| $-(A\equiv B)$ | Choose any sign pair; for $(++)$ or $(--)$ record an explicit disequality. Opposite signs already force distinctness. |

Rule **F** equates labels on occurrences of the same formula. Close the equations under symmetry and transitivity. Congruence equates the output labels of two negations, implications or identities on the branch when their corresponding input labels are equal. It does *not* infer equal inputs from equal outputs. Close a branch when it equates opposite signs or when both $a=b$ and $a\ne b$ hold. Decompose an occurrence only once and add only new equalities (Golińska-Pilarek, Huuskonen and Zawidzki, §3.1, Fig. 1).

**Closed tableau.** Put $K=p\equiv q$, $I=p\to q$, $J=q\to p$, $H=p\leftrightarrow q=\neg(I\to\neg J)$, where the last equals sign introduces shorthand. Test $K\land\neg H$.

1. The positive root is $+\neg(K\to\neg\neg H)$. Negation and negative implication give $+K,-\neg\neg H$; two negations give $-H$.
2. From $+K$ there are two branches: *both* atoms have positive equal labels, or *both* have negative equal labels. Keep these occurrences on their respective branches.
3. On each branch $-H$ yields $+(I\to\neg J)$. Its three children, after stripping the negation on $J$, carry respectively $(-I,+J)$, $(-I,-J)$ and $(+I,-J)$. In the first two, expand $-I$ to $+p,-q$; in the third, expand $-J$ to $+q,-p$.
4. Every one of the six branches now has an atom with one sign from step 2 and the opposite sign from step 3. Rule **F** equates its two occurrence labels and the opposite-sign closure rule closes the branch. There is no need to finish expanding a closed branch.

**An open saturated branch.** Reverse the roles: test $H\land\neg K$. Before reading on, choose signs for $p,q$ that agree in truth but still allow different denotations. Here is one path; labels are fresh on the row that introduces them.

| Expand | Add to this branch |
| --- | --- |
| $r^+:\neg(H\to\neg\neg K)$ | $s^-:H\to\neg\neg K$ |
| $s^-$ | $a^+:H,\ b^-:\neg\neg K$ |
| $a^+,b^-$ | $c^-:I\to\neg J,\ d^+:\neg K$ |
| $c^-,d^+$ | $e^+:I,\ f^-:\neg J,\ g^-:K$ |
| $f^-$ | $h^+:J$ |
| $e^+,h^+$ (choose $++$ twice) | $i^+:p,\ j^+:q,\ k^+:q,\ l^+:p$ |
| $g^-$ (choose $++$) | $m^+:p,\ n^+:q,\ m\ne n$ |

Apply **F** and equality closure: the $p$-class is $\{i,l,m\}$ and the $q$-class $\{j,k,n\}$; all other classes are singletons. This partition represents *all* within-class equations, including reflexive ones. The distinct compound occurrences have no matching connective with pairwise equal inputs, so congruence adds no cross-class equation. Every compound has been expanded. No opposite signs meet, and $m,n$ remain in different classes. This path is saturated and open; the omitted alternative paths do not matter for satisfiability.

**Read a model.** The branch demands two different designated values and a non-designated value. Give the $p$-class value 1, the $q$-class value 2, other positive labels 1, negative labels 0. Use the [three-denotation tables](sci-three-denotations.md) to interpret the connectives. Both arrows return 1, so $H$ returns 1; $K$ returns 0 because $1\ne2$. Hence the root returns 1. This is a small realization of the branch, not the assertion that *all* unconstrained same-sign labels must be merged. The general construction keeps label-equivalence classes as representatives and completes unspecified operation values (§3.2, Propositions 6–12). For a positive-root satisfiability branch it is safe to adjoin fresh default elements of both statuses when completing the operations: even a branch consisting just of $+p$ must yield a model with a non-designated element.

## Depends on

- [SCI formulas and denotations](sci-denotations.md)
- [Classical propositional tableaux](propositional-semantic-tableau.md)

## Proof depends on

- [SCI formulas and denotations](sci-denotations.md)
- [The canonical three-denotation model](sci-three-denotations.md)

## Sources

- Golińska-Pilarek, Huuskonen and Zawidzki, [CADE-28 (2021)](https://doi.org/10.1007/978-3-030-79876-5_3), [arXiv:2104.14697v1](https://arxiv.org/abs/2104.14697), §§3.1–3.2, Fig. 1 and the branch model. The two tableaux above are worked applications of these rules.
