# Counting CTL formula of a two-counter machine

Let $M$ be a two-counter machine with counters $C, D$ taking nonnegative integer values and instructions $I_1, \ldots, I_n$, where $n \ge 1$. For $X \in \{C, D\}$, an instruction is an increment of $X$ with target $j$, which adds $1$ to $X$ and continues at $I_j$; a test of $X$ with zero target $j$ and decrement target $k$, which continues at $I_j$ if $X = 0$ and otherwise subtracts $1$ from $X$ and continues at $I_k$; or a halt instruction. All targets lie in $\{1, \ldots, n\}$, and execution starts at $I_1$ with both counters $0$.

The atomic propositions are $p_0, p_1, p_2, \ldots$, indexed by the natural numbers. The seven operation propositions $C^{\oplus}, C^{\ominus}, C^{0}, D^{\oplus}, D^{\ominus}, D^{0}, \mathit{halt}$ are $p_0, p_1, \ldots, p_6$, in this order, and form the set $\mathcal P$; the instruction proposition $q_i$ of $I_i$ is $p_{6+i}$ for $1 \le i \le n$. So these $n + 7$ propositions are pairwise distinct. This indexing is this page's own: the source names the propositions without fixing them. Write $\top$ for $\neg(q_1 \wedge \neg q_1)$, $\varphi \vee \psi$ for $\neg(\neg\varphi \wedge \neg\psi)$ and $\varphi \Rightarrow \psi$ for $\neg(\varphi \wedge \neg\psi)$; an empty conjunction stands for $\top$, as in item 1 when $n = 1$. For a constraint $B$, write $\mathsf{EF}_{[B]}\,\varphi$ for $\mathsf E\top\,\mathsf U_{[B]}\,\varphi$, $\mathsf{AF}_{[B]}\,\varphi$ for $\mathsf A\top\,\mathsf U_{[B]}\,\varphi$ and $\mathsf{AG}_{[B]}\,\varphi$ for $\neg\mathsf{EF}_{[B]}\,\neg\varphi$. Without a subscript, $\mathsf{AF}$ and $\mathsf{AG}$ carry the constraint $\sharp\top \ge 0$, which every prefix satisfies. Finally $\mathsf{EX}\,\varphi$ is $\mathsf{EF}_{[\sharp\top = 1]}\,\varphi$, which holds at a state exactly when some successor satisfies $\varphi$, and $\mathsf{AX}\,\varphi$ is $\neg\mathsf{EX}\,\neg\varphi$.

**Definition.** The counting CTL formula $\Phi_M$ of $M$ is the conjunction of $q_1$ and of the following formulas.

1. Along every run, each position carries exactly one instruction proposition: $\mathsf{AG}\,\bigvee_{i=1}^{n}\bigl(q_i \wedge \bigwedge_{j \ne i} \neg q_j\bigr)$.
2. Along every run, each position carries exactly one operation proposition: $\mathsf{AG}\,\bigvee_{p \in \mathcal P}\bigl(p \wedge \bigwedge_{p' \in \mathcal P \setminus \{p\}} \neg p'\bigr)$.
3. For each instruction $I_i$, the step formula
    - $\mathsf{AG}\,\bigl(q_i \Rightarrow (X^{\oplus} \wedge \mathsf{AX}\,q_j)\bigr)$ if $I_i$ is an increment of $X$ with target $j$;
    - $\mathsf{AG}\,\bigl(q_i \Rightarrow ((X^{0} \wedge \mathsf{AX}\,q_j) \vee (X^{\ominus} \wedge \mathsf{AX}\,q_k))\bigr)$ if $I_i$ is a test of $X$ with zero target $j$ and decrement target $k$;
    - $\mathsf{AG}\,\bigl(q_i \Rightarrow (\mathit{halt} \wedge \mathsf{AX}\,\mathit{halt})\bigr)$ if $I_i$ is a halt instruction.
4. For each $X \in \{C, D\}$, along every run, no position is labeled $X^{0}$ when the positions before it carry more $X^{\oplus}$ than $X^{\ominus}$ labels, and none is labeled $X^{\ominus}$ when they carry as many of each: $\mathsf{AG}_{[\sharp X^{\oplus} - \sharp X^{\ominus} > 0]}\,\neg X^{0} \wedge \mathsf{AG}_{[\sharp X^{\oplus} - \sharp X^{\ominus} = 0]}\,\neg X^{\ominus}$.
5. $\mathsf{AF}\,\mathit{halt}$.

The conjunct $q_1$ is this page's own: the source's conjunction of the formulas 1 to 5 leaves the first instruction free, while the halting problem it reduces from starts at $I_1$. The source writes the second constraint of item 4 as $\sharp X^{\oplus} = \sharp X^{\ominus}$.

## Depends on

- [Counting CTL](counting-ctl.md)
- [Formula](formula.md)
- [Constraint](constraint.md)

## Proof depends on

None.

## Sources

- F. Laroussinie, A. Meyer and E. Petonnet, *Counting CTL*, Logical Methods in Computer Science 9(1), 2013, paper 3, <https://doi.org/10.2168/LMCS-9(1:3)2013>; numbers from arXiv:1211.4651v4, <https://arxiv.org/abs/1211.4651v4>: Section 5, proof of Theorem 5.1, p. 20, for the propositions and the formulas 1 to 5; Section 4.3, proof of Theorem 4.12, p. 19, for the two-counter machines; Section 2.2, Definition 2.2, p. 4, and Remark 2.5, p. 5, for the abbreviations.
