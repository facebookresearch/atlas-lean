# Halpern–Moses complexity of logics of knowledge

For multi-agent logics of knowledge and belief, satisfiability is PSPACE-complete, and adding common knowledge raises it to EXPTIME-complete once there are at least two agents; single-agent S5 and KD45 remain NP-complete.

**Theorem (Halpern and Moses, 1992).** For $n \ge 1$ agents, let $\mathbf K_n$, $\mathbf T_n$, $\mathbf{S4}_n$, $\mathbf{S5}_n$ and $\mathbf{KD45}_n$ be the multi-modal logics with one knowledge operator $K_i$ per agent satisfying the respective axioms. Satisfiability is $\mathrm{PSPACE}$-complete for $\mathbf K_n$, $\mathbf T_n$ and $\mathbf{S4}_n$ for every $n \ge 1$, and for $\mathbf{S5}_n$ and $\mathbf{KD45}_n$ for every $n \ge 2$; for $n = 1$ satisfiability of $\mathbf{S5}_1$ and $\mathbf{KD45}_1$ is $\mathrm{NP}$-complete. If the language is extended with operators $E$ (everybody knows) and $C$ (common knowledge) for a group of at least two agents, satisfiability becomes $\mathrm{EXPTIME}$-complete for each of these logics.

## Expansion

The $\mathrm{PSPACE}$ upper bounds come from tableau constructions exploring one branch at a time; lower bounds adapt Ladner's encoding of quantified Boolean formulas, and with two agents the alternation of agents simulates the transitivity-free structure needed even under $\mathbf{S5}$ axioms. With common knowledge, write $E\psi$ for the conjunction of the $K_i \psi$ over the agents $i$ of the group. If $C\varphi$ says that $\varphi$ holds at every world reached by a chain of one or more steps of these agents, then $C\varphi$ is the greatest fixed point of $X \mapsto E(\varphi \wedge X)$. If chains with zero steps count as well, as on the page on [satisfaction relative to a set of worlds](sat-at.md), it is the greatest fixed point of $X \mapsto \varphi \wedge EX$. The two readings differ: at a world without successors where $\varphi$ is false, $C\varphi$ is true in the first and false in the second. The $\mathrm{EXPTIME}$ bounds come from polynomial-time reductions between the satisfiability problems of the logic with common knowledge and of propositional dynamic logic; this does not say that the two logics have the same expressive power on the same models.

Key unstated prerequisites needed before this node is ready for formalization:

- Canonical-model completeness of the multi-agent logics with common knowledge
- Polynomial-time reductions between satisfiability in the logic of common knowledge and satisfiability in propositional dynamic logic

## Depends on

- [Soundness and completeness of multi-agent K](public-announcement-logic/soundness-and-completeness-of-multi-agent-k.md)

## Proof depends on

- [Soundness and completeness of multi-agent K](public-announcement-logic/soundness-and-completeness-of-multi-agent-k.md)
- [Fischer–Ladner and Pratt: PDL satisfiability is EXPTIME-complete](../../kripke-semantics/fischer-ladner-pdl-exptime.md)

## Sources

- J. Y. Halpern and Y. Moses, "A guide to completeness and complexity for modal logics of knowledge and belief", Artificial Intelligence 54(3) (1992), 319–379, [doi:10.1016/0004-3702(92)90049-4](https://doi.org/10.1016/0004-3702%2892%2990049-4) (main theorems).
