# Perfect channel-system reachability is undecidable

A one-channel system consists of a finite set $Q$ of control states with an initial state $q_0$, a finite channel alphabet $\Sigma$, and finitely many rules that send a letter, receive a letter, or change control state silently. Its configurations are pairs $(q,w)$ with $q \in Q$ and $w \in \Sigma^\star$. The channel is an unbounded FIFO queue: a send of $a$ changes $w$ to $aw$, a receive of $a$ is enabled when $w = w'a$ and changes it to $w'$, and a silent rule leaves $w$ unchanged.

The *perfect reachability problem* asks, given such a system and a target configuration $(q_f,w_f)$ with $q_f \ne q_0$, whether a finite sequence of these exact transitions leads from $(q_0,\varepsilon)$ to $(q_f,w_f)$. This problem is undecidable when $|\Sigma| \ge 2$.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- S. Lasota and I. Walukiewicz, "Alternating timed automata", *ACM Transactions on Computational Logic* 9(2), article 10, 27 pages, 2008, doi:10.1145/1342991.1342994; conference version in *Foundations of Software Science and Computation Structures (FoSSaCS 2005)*, Lecture Notes in Computer Science 3441, pp. 250–265, 2005, doi:10.1007/978-3-540-31982-5_16. Read in arXiv:cs/0512031v2: Definition 8 (channel systems and perfect transitions), Definition 9 (the reachability problem's input and target), and Theorem 6 (undecidability of perfect reachability for $|\Sigma| \ge 2$, attributed there to Brand and Zafiropulo).
- D. Brand and P. Zafiropulo, "On communicating finite-state machines", *Journal of the ACM* 30(2):323–342, 1983, doi:10.1145/322374.322380 (the original source cited for the undecidability result).
