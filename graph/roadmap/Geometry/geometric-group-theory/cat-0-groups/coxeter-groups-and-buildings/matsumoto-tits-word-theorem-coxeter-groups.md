# Matsumoto–Tits word theorem for Coxeter groups

Any two reduced expressions for the same element of a Coxeter system $(W, S)$ are connected solely by finite-order braid moves $(stst\cdots)_{m_{st}} \leftrightarrow (tsts\cdots)_{m_{st}}$ ($m_{st} < \infty$), and any word reduces via braid moves and cancellations $s^2 \to 1$; hence every finitely generated Coxeter group has a solvable word problem.

Let $(W, S)$ be a Coxeter system with Coxeter matrix $(m_{st})_{s, t \in S}$. An **M-operation** (elementary move) on a word over $S$ is either:

- a **braid move**: replacing an alternating subword $s t s t \cdots$ of length $m_{st} < \infty$ by the opposite alternating word $t s t s \cdots$ of length $m_{st}$; or
- a **nil-move (cancellation)**: deleting an adjacent pair $s s$ ($s \in S$).

**Theorem (Matsumoto, 1964; Tits, 1969).** Let $(W, S)$ be a Coxeter system.

1. Any two reduced expressions for the same element $w \in W$ are connected by a finite sequence of braid moves (no nil-moves required).
2. Every non-reduced word over $S$ can be transformed by a finite sequence of braid moves into a word containing an adjacent repeated letter $s s$, and hence reduced to a minimal-length word via braid moves and nil-moves. Consequently, every finitely generated Coxeter group has a solvable word problem.
3. (**Special subgroups — Bourbaki, Ch. IV, §1.8.**) For every subset $T \subseteq S$, the **special subgroup** $W_T = \langle T \rangle \le W$ is itself a Coxeter group with Coxeter system $(W_T, T)$ induced by restricting $(m_{st})$ to $T \times T$, and the length of any $w \in W_T$ in $(W_T, T)$ equals its length in $(W, S)$.

**Proof outline.** Proceed by induction on $\ell(w)$ using the exchange condition. Given two reduced expressions $s_1 \cdots s_q$ and $t_1 \cdots t_q$ for $w$ with $s_1 \ne t_1$, let $s = s_1$ and $t = t_1$. Repeatedly applying the exchange condition to alternate prefixes $s, t, s, t, \dots$ produces a reduced expression for $w$ beginning with the alternating word $(s t s \cdots)_{m_{st}}$ of length $m_{st}$ (forcing $m_{st} < \infty$ because $q = \ell(w)$ is finite). One braid move switches this prefix to $(t s t \cdots)_{m_{st}}$, and the induction hypothesis on length $q - 1$ connects both halves to the original reduced expressions. Part (2) follows from the deletion condition and part (1), and part (3) follows because no braid move or nil-move can introduce letters outside $T$.

## Depends on

- [Solvable word problem](../../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/word-problem-solvable.md)
- [Strong exchange and deletion conditions for Coxeter groups](coxeter-strong-exchange-and-deletion-conditions.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Braid relation](../../../../GroupTheory/presentations-and-decision-problems/braid-and-artin/artin-groups/braid-relation.md)

## Proof depends on

- [Strong exchange and deletion conditions for Coxeter groups](coxeter-strong-exchange-and-deletion-conditions.md)

## Sources

- Hideya Matsumoto, *Générateurs et relations des groupes de Weyl généralisés*, Comptes Rendus Hebdomadaires des Séances de l'Académie des Sciences (Paris) 258 (1964), 3419–3422.
- Jacques Tits, *Le problème des mots dans les groupes de Coxeter*, in *Symposia Mathematica (INDAM, Rome, 1967/68)*, Vol. 1, Academic Press, 1969, 175–185.
- Nicolas Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Elements of Mathematics, Springer, 2002, [DOI 10.1007/978-3-540-89394-3](https://doi.org/10.1007/978-3-540-89394-3), Chapter IV, Section 1.8.
- Michael W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society Monographs 32, Princeton University Press, 2008, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691131382/the-geometry-and-topology-of-coxeter-groups), Chapters 3–4.
