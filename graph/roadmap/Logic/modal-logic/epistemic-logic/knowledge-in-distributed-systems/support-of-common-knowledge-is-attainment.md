# Under knowledge consistency, a processor supports common knowledge exactly when the system has attained it

Consider a system with a set $P$ of processors at a given time, a set of formulas that contains $K_i \varphi$ for every formula $\varphi$ in it and every $i \in P$, the truth of these formulas at that time, and a formula $p$ of the set, as in [supporting and attaining common knowledge](supporting-and-attaining-common-knowledge.md). The page assumes the system is *knowledge consistent* at that time: for every processor $i \in P$ and every formula $\varphi$, if $K_i \varphi$ is true, then $\varphi$ is true. Then for every processor $i \in P$, $i$ supports $C p$ if and only if the system has attained $C p$.

## Proof sketch

The source's proof of Lemma 1 (p. 54): "The 'if' direction follows from the definition. For the other direction, assume, to the contrary, that $i$ supports $Cp$ and $j$ does not. There is a formula $q = K_{i_1} K_{i_2} \cdots K_{i_n} p$, such that $j$ does not know $q$, but $i$ claims to know $K_j q$. The system is therefore not knowledge consistent, a contradiction."

## Remarks

The source derives knowledge consistency from its standing assumptions on processors: "From our assumptions above, it follows that the system will always be in a knowledge consistent state: whenever $K_i p$ is true, $p$ is true (i.e., the axiom $K_i p \supset p$ is satisfied)." (p. 54). The page adds knowledge consistency as its hypothesis in place of those assumptions.

## Depends on

- [Supporting and attaining common knowledge](supporting-and-attaining-common-knowledge.md)

## Proof depends on

None.

## Sources

- J. Y. Halpern and Y. Moses, "Knowledge and common knowledge in a distributed environment", in *Proceedings of the Third Annual ACM Symposium on Principles of Distributed Computing (PODC '84)*, 1984, pp. 50–61, doi:[10.1145/800222.806735](https://doi.org/10.1145/800222.806735), [open copy](https://groups.csail.mit.edu/tds/papers/Halpern/podc84.pdf): p. 54 (knowledge consistency and Lemma 1 with its proof).
