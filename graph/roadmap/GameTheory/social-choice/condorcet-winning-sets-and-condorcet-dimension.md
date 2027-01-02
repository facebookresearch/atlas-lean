# Condorcet winning sets and the Condorcet dimension

An election consists of a finite nonempty set $V$ of voters, a finite nonempty set $C$ of candidates and, for each voter $v \in V$, a strict linear order $\succ_v$ on $C$; $a \succ_v b$ means that $v$ prefers $a$ to $b$. For a set $S \subseteq C$ and a candidate $a \in C$, write $a \succ_v S$ when $a \succ_v s$ for every $s \in S$.

A set $S \subseteq C$ is a **Condorcet winning set** if every candidate $a \in C \setminus S$ satisfies

$$
2\,\bigl|\{v \in V : a \succ_v S\}\bigr| < |V|,
$$

that is, fewer than half of the voters prefer $a$ to every member of $S$. Since the orders are strict and $a$ is not in $S$, this holds exactly when more than half of the voters rank at least one member of $S$ above $a$; different voters may rank different members of $S$ above $a$.

The **Condorcet dimension** of the election is the least size $|S|$ of a Condorcet winning set $S$. It is well defined, since $C$ itself is a Condorcet winning set: no candidate lies outside it. The empty set is never one, because every voter prefers each candidate to every member of $\emptyset$ and $V$ is nonempty, so the Condorcet dimension is at least $1$.

## Remarks

The source's claims beyond the statement above. An election has Condorcet dimension $1$ exactly when it has a [Condorcet winner](voting-rules-and-majority-relations/voting-rules/is-condorcet-winner.md) (Elkind, Lang and Saffidine, §2, p. 187; also §4, p. 188, for an odd number of voters).

## Depends on

None.

## Proof depends on

None.

## Sources

- Edith Elkind, Jérôme Lang and Abdallah Saffidine, *Choosing collectively optimal sets of alternatives based on the Condorcet criterion*, Proceedings of the Twenty-Second International Joint Conference on Artificial Intelligence (IJCAI 2011), pp. 186–191: §2, Definition 1 (Condorcet winning sets as the $\tfrac12$-winning sets), the definition of the Condorcet dimension after Proposition 1, and the example $\theta = \tfrac12$, $k = 1$ (the Condorcet dimension is $1$ exactly when there is a Condorcet winner), p. 187; §4, p. 188 (the same, for an odd number of voters). <https://www.ijcai.org/Proceedings/11/Papers/042.pdf>
- Moses Charikar, Alexandra Lassota, Prasanna Ramakrishnan, Adrian Vetta and Kangning Wang, *Six Candidates Suffice to Win a Voter Majority*, Proceedings of the 57th Annual ACM Symposium on Theory of Computing (STOC 2025), pp. 1590–1601, <https://doi.org/10.1145/3717823.3718235>. Version read: arXiv:2411.03390v4, §2, p. 8 ($\alpha$-undominated committees; Condorcet winning sets as the $\tfrac12$-undominated committees, and the Condorcet dimension as the least size of one). <https://arxiv.org/abs/2411.03390v4>
