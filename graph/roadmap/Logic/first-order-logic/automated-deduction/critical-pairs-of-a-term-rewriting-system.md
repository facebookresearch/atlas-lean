# Critical pairs of a term rewriting system

Let $l_1 \to r_1$ be a rule of a term rewriting system over an infinite set of variables, and let $l_2 \to r_2$ be a variant of one of its rules, obtained by a bijective renaming of variables, that shares no variables with $l_1 \to r_1$. Let $p$ be a position of $l_1$ such that $l_1|_p$ is not a variable and $l_1|_p$ and $l_2$ are unifiable with most general unifier $\sigma$ (if both rules come from the same rule, $p$ is not the root). Then $(\sigma(r_1), \sigma(l_1)[\sigma(r_2)]_p)$ is a *critical pair*. A finite term rewriting system has finitely many critical pairs up to renaming of variables.

## Sources

- U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for Informatics, 2019/20, Section 4.4, definition of critical pairs and the note on overlaps of a rule with itself; finiteness: Corollary 4.16 and its proof, <https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>
