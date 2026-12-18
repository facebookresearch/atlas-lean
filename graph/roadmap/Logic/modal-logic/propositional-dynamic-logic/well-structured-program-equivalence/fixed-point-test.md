# The fixed-point test

Consider a relational model with set of states $W$, in which a program $p$ denotes a binary relation $R_p \subseteq W \times W$. The proposition $\mathrm{Fix}(p)$ holds at a state $a$ when the only state to which $p$ can relate $a$ is $a$ itself, so that no terminating run of $p$ from $a$ changes the state; its truth set is

$$
\mathrm{Fix}(p) = \{a \in W \mid (\forall b \in W)\ (a, b) \in R_p \rightarrow a = b\}.
$$

The proposition $\mathrm{fix}(p)$ is $\mathrm{Fix}(p) \land \langle p \rangle \mathsf{T}$, where $\langle p \rangle \mathsf{T}$ is true at $a$ when $(a, b) \in R_p$ for some $b \in W$.

## Depends on

None.

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 2, p. 2 (the operations $\mathrm{Fix}$ and $\mathrm{fix}$).
