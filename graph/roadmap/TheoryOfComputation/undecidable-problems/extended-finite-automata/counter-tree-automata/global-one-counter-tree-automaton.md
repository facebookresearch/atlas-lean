# Global one-counter tree automata and their languages

A global one-counter tree automaton is a tuple $\mathcal A=(Q,\Sigma,q_0,\Delta)$. The state set $Q$ and ranked alphabet $\Sigma$ are finite, $q_0\in Q$, and $\Delta$ is a finite set of rules of two kinds:

- An $\varepsilon$-rule $q\xrightarrow{p/z}q'$ changes the state without reading a symbol.
- A read rule $q\xrightarrow{p/z}\sigma(q_1,\ldots,q_n)$ reads a symbol $\sigma$ of rank $n\geq 0$ and assigns its ordered children the indicated states. For $n=0$ it produces a leaf.

A configuration $(t,c)$ consists of a finite ordered tree over $\Sigma$ with states allowed as additional leaves, and **one** counter $c\in\mathbb N$. A rule acts on the lexicographically first state position (positions are strings of child indices). It replaces that state by the right-hand side of the rule, leaving the rest of the tree unchanged. Its guard $p$ tests either $c=0$, $c>0$, or nothing. The integer update $z$ is allowed only if $c+z\geq 0$; the next configuration has counter $c+z$. Branching does not copy the counter.

The language $L(\mathcal A)$ consists of the ground trees $t$ for which a finite sequence of such steps takes $(q_0,0)$ to $(t,c)$ for **some** $c\in\mathbb N$. The final counter need not be zero.

## Depends on

- [Ranked alphabets and their ground trees](../../../omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)

## Proof depends on

None.

## Sources

- L. Herrmann and R. Mörbitz, [“Global one-counter tree automata”](https://doi.org/10.1016/j.tcs.2026.115840), *Theoretical Computer Science* 1071 (2026), 115840. [arXiv:2406.15090v1](https://arxiv.org/abs/2406.15090v1), §§2–3, pp. 2–4 (ranked trees, automaton model, computations, and language).
