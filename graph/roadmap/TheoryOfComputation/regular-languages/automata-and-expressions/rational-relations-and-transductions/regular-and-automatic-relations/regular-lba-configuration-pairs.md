# A regular relation of linear bounded automaton configuration pairs

Let $A$ be a linear bounded automaton with finite state set $Q$ and finite tape alphabet $\Gamma$. Its tape on input $x$ is $\alpha x\beta$, where the end markers $\alpha$ and $\beta$ cannot be overwritten or crossed. Use disjoint symbols for states and tape letters, and a delimiter $d$ in neither set. Put $\Delta=Q\cup\Gamma\cup\{d\}$. If a configuration $C$ has tape $a_0\ldots a_n$, state $q$ and head on $a_j$, encode it by

$$
e(C)=d\,a_0\cdots a_{j-1}\,q\,a_j\cdots a_n\,d.
$$

Here $a_0=\alpha$, $a_n=\beta$, and no interior cell contains an end marker. The state stands immediately before the scanned cell, even at an end marker.

**Lemma.** From $A$ one can construct a finite automaton recognizing the convolutions of exactly the following pairs over $\Delta$:

$$
\bigl(e(D_1)\cdots e(D_m),\ e(C_0)e(C_1)\cdots e(C_m)\bigr).
$$

Here $m\ge 0$, $C_0$ is an initial configuration on some input, $C_m$ is accepting, and $D_{i+1}$ is an immediate successor of $C_i$ for every $0\le i<m$. In particular, the relation does **not** require $D_i=C_i$. For $m=0$ the first word is empty and $C_0$ must be both initial and accepting.

## Proof idea

A finite automaton can check a single transition by comparing the two encodings: away from the head the tape letters agree, and the change near the head is one of finitely many transition patterns. A step preserves tape length, so each paired block $e(D_{i+1}),e(C_i)$ ends simultaneously. The automaton repeats this check, then reads $e(C_m)$ against padding on the first track. The initial and accepting conditions are regular tests on the first and last blocks of the second track. No comparison of the lengths of unrelated configurations is needed.

## Depends on

- [Regular relations](regular-relations.md)
- [Linear bounded automaton](../../../../context-sensitive-languages/linear-bounded-automata/linear-bounded-automaton.md)
- [Configuration of a linear bounded automaton](../../../../context-sensitive-languages/linear-bounded-automata/lbaconfig.md)
- [One step of a linear bounded automaton](../../../../context-sensitive-languages/linear-bounded-automata/step.md)

## Proof depends on

- [LBA steps preserve tape length](../../../../context-sensitive-languages/linear-bounded-automata/step-tape-length.md)

## Sources

- P. Barceló, D. Figueira and L. Libkin, “Graph Logics with Rational Relations,” *Logical Methods in Computer Science* 9(3), paper 1 (2013), [doi:10.2168/LMCS-9(3:1)2013](https://doi.org/10.2168/LMCS-9%283%3A1%292013). [arXiv:1304.4150v2](https://arxiv.org/abs/1304.4150v2), §5.1, p. 13, joint proof of Theorem 5.1 and Proposition 5.3: the immediate-successor relation and the construction of $R_A$. The tracks here are listed in the opposite order, with the shorter word first.
