# The L versus NL question

Can nondeterministic logarithmic space be simulated deterministically in logarithmic space? The question asks whether $\mathsf{L} = \mathsf{NL}$, equivalently whether reachability in directed graphs is decidable by a deterministic Turing machine using $O(\log n)$ work-tape cells.

Machines are multitape Turing machines with a read-only input tape; only work-tape cells count toward space. $\mathsf{L} = \mathrm{DSPACE}(O(\log n))$ and $\mathsf{NL} = \mathrm{NSPACE}(O(\log n))$, where $n$ is the input length.

**Question.** Is $\mathsf{L} = \mathsf{NL}$? The conjecture is $\mathsf{L} \ne \mathsf{NL}$.

Let $\mathrm{STCON}$ be the set of triples $(G, s, t)$ where $G$ is a directed graph on vertex set $\{1, \dots, m\}$ given by its adjacency matrix, $s, t \in \{1, \dots, m\}$, and there is a directed path from $s$ to $t$ (the path of length $0$ counts, so $(G, s, s)$ is always a yes-instance). Jones showed that $\mathrm{STCON}$ is $\mathsf{NL}$-complete under log-space many-one reductions. Since $\mathsf{L}$ is closed under such reductions, $\mathsf{L} = \mathsf{NL}$ holds if and only if $\mathrm{STCON} \in \mathsf{L}$.

## Depends on

- [Deterministic logarithmic space](../../time-and-space-complexity-classes/log-space.md)
- [The complexity class NL](../../time-and-space-complexity-classes/nl.md)
- [Log-space many-one reductions](../../time-and-space-complexity-classes/log-space-red.md)
- [Reachability in a directed graph](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/adjacency-list/reachable.md)

## Proof depends on

None.

## What would settle it

- A deterministic algorithm deciding $\mathrm{STCON}$, or any other $\mathsf{NL}$-complete problem, in space $O(\log n)$ would prove $\mathsf{L} = \mathsf{NL}$.
- A proof that $\mathrm{STCON}$ needs $\omega(\log n)$ deterministic space would prove $\mathsf{L} \ne \mathsf{NL}$; since $\mathsf{NL} \subseteq \mathsf{P}$ (see [NL is contained in P](../../containments-between-time-and-space-classes/nl-subset-p.md)), it would also give $\mathsf{L} \ne \mathsf{P}$.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Known: $\mathsf{L} \subseteq \mathsf{NL} \subseteq \mathrm{DSPACE}(O(\log^2 n))$ by Savitch's theorem; $\mathsf{NL}$ is closed under complement (Immerman; Szelepcsényi; see [Immerman-Szelepcsenyi theorem](../../immerman-szelepcsenyi.md)); and reachability in undirected graphs lies in $\mathsf{L}$ (Reingold). In the restricted jumping automaton on graphs model, Cook and Rackoff show that directed reachability needs space $\Omega(\log^2 n / \log\log n)$.

## Sources

- N. D. Jones, "Space-bounded reducibility among combinatorial problems", *Journal of Computer and System Sciences* 11(1) (1975), 68–85, https://doi.org/10.1016/S0022-0000(75)80050-X.
- W. J. Savitch, "Relationships between nondeterministic and deterministic tape complexities", *Journal of Computer and System Sciences* 4(2) (1970), 177–192, https://doi.org/10.1016/S0022-0000(70)80006-X.
- N. Immerman, "Nondeterministic space is closed under complementation", *SIAM Journal on Computing* 17(5) (1988), 935–938, https://doi.org/10.1137/0217058.
- R. Szelepcsényi, "The method of forced enumeration for nondeterministic automata", *Acta Informatica* 26(3) (1988), 279–284, https://doi.org/10.1007/BF00299636.
- O. Reingold, "Undirected connectivity in log-space", *Journal of the ACM* 55(4) (2008), Article 17, https://doi.org/10.1145/1391289.1391291.
- S. A. Cook and C. W. Rackoff, "Space lower bounds for maze threadability on restricted machines", *SIAM Journal on Computing* 9(3) (1980), 636–652, https://doi.org/10.1137/0209048.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, https://doi.org/10.1017/CBO9780511804090.
