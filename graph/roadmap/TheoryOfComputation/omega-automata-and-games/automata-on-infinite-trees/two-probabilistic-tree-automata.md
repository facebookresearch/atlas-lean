# Two probabilistic tree automata from a simple word automaton

Let $A=(Q,q_0,\delta)$ be a [simple probabilistic word automaton](simple-probabilistic-word-automata.md)
over a finite alphabet $\Sigma$. The two [probabilistic tree automata](probabilistic-tree-language.md)
$A_1=(Q,q_0,\eta_1)$ and $A_2=(Q,q_0,\eta_2)$ keep the alphabet, states and initial state of $A$.

Write $[x]$ for unit mass at $x$. For each state $p$ and letter $a$, write
$\delta(p,a)=\tfrac12[r]+\tfrac12[s]$, allowing $r=s$. Define

$$
\begin{aligned}
\eta_1(p,a)&=\tfrac12[(r,r)]+\tfrac12[(s,s)],\\
\eta_2(p,a)&=\tfrac12[(r,s)]+\tfrac12[(s,r)].
\end{aligned}
$$

Thus $A_1$ gives both children the same randomly chosen successor. In $A_2$ the random choice
sets the order of the two successors.

## Depends on

- [Simple probabilistic word automata](simple-probabilistic-word-automata.md)
- [Probabilistic tree automata](probabilistic-tree-language.md)

## Proof depends on

None.

## Sources

- R. Berthon et al., [*Alternating Tree Automata with Qualitative Semantics*](https://arxiv.org/abs/2002.03664v2),
  *ACM Transactions on Computational Logic* 22(1), article 7, 2020. See arXiv:2002.03664v2, §§2, 2.3 and 2.7,
  and the two constructions between Theorem 4.2 and Lemma 4.3, p. 18.
