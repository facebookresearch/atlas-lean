# The three-state automaton of a prefix correspondence instance

Let $(u_i,v_i)$, $i\in I=\{1,\ldots,n\}$, be a prefix Post correspondence instance over the finite alphabet $B$. Choose a symbol $\#$ not in $B$. The two-tape automaton has state set $\{X,U,V\}$, first alphabet $I$, and second alphabet $C=B\cup\{\#\}$. Its distinguished state is $X$. A label $i\mid z$ reads the single index $i$ on the first tape and the nonempty word $z$ on the second.

The following rules give **all** its transitions. For each $i$, apply them once with $(S,w)=(U,u_i)$ and once with $(S,w)=(V,v_i)$:

- On $i\mid w$, there are transitions from $X$ to $S$ and from $S$ to $S$.
- For each $z\in C^+$ of length at most $|w|$ that is **not** a prefix of $w$, there is a loop from $X$ to $X$ on $i\mid z$.
- For each such $z$ that does **not** start with $\#$, there is also a transition from $S$ to $X$ on $i\mid z$.

The restriction on the first letter of $z$ applies to the return to $X$, not to the loop at $X$.

## Depends on

- [The prefix Post correspondence problem](prefix-post-correspondence.md)
- [Multi-tape automata on infinite words](multi-tape-automata-on-infinite-words.md)

## Proof depends on

None.

## Sources

- T. Jolivet and J. Kari, [“Undecidable properties of self-affine sets and multi-tape automata”](https://doi.org/10.1007/978-3-662-44522-8_30), *MFCS 2014*, LNCS 8634, pp. 352–364; [arXiv:1401.0705v2](https://arxiv.org/abs/1401.0705v2), proof of Theorem 2.5, transitions (1)–(6).
