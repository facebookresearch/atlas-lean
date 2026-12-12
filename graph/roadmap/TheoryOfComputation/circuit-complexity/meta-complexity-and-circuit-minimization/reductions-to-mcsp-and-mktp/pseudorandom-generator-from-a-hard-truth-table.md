# Pseudorandom generator built from a given hard truth table

For every $\varepsilon > 0$ there are $c, d \in \mathbb N$ such that the following holds. The truth table of a Boolean function $f_{cn} : \{0,1\}^{cn} \to \{0,1\}$ of [circuit complexity](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md) at least $2^{\varepsilon c n}$ can be transformed, in time $2^{O(n)}$, into a generator $G_{dn} : \{0,1\}^{dn} \to \{0,1\}^{2^n}$ that runs in time $2^{O(n)}$ and has [hardness](hardness-of-a-pseudorandom-generator.md) $H(G_{dn}) > 2^n$.

## Depends on

- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)
- [Hardness of a pseudorandom generator](hardness-of-a-pseudorandom-generator.md)

## Sources

- Valentine Kabanets, Jin-Yi Cai, "Circuit Minimization Problem", *Proceedings of the 32nd Annual ACM Symposium on Theory of Computing (STOC)*, 2000, https://doi.org/10.1145/335305.335314; read in the full version dated 15 November 1999, ECCC TR99-045, <https://eccc.weizmann.ac.il/report/1999/045/>, whose numbering the locators follow: Theorem 5 (Section 2.2), "the following result that can be readily extracted from [IW97]".
- R. Impagliazzo and A. Wigderson, "P = BPP if E requires exponential circuits: derandomizing the XOR lemma", *Proceedings of the 29th Annual ACM Symposium on Theory of Computing (STOC)*, 1997, pp. 220–229, https://doi.org/10.1145/258533.258590; read in the proceedings version from Wigderson's site, <https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/IW97/proc.pdf>, as [IW97] of Kabanets and Cai.
