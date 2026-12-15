# A lossy counter machine has finitely many reachable configurations exactly when its bad run encodings form a DRA language

Let $M$ be a [lossy counter machine](../../../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md) with counters $c_1, \ldots, c_4$, locations $Q$, initial location $q_0$ and transitions $\Delta$, and let $\mathrm{Reach}(M)$ be its set of configurations reachable from $q_0$ with all counters $0$. Over the alphabet $(Q \cup \Delta \cup \{c_1, \ldots, c_4\}) \times \mathbb A$, let $L_M$ be the set of reversal encodings of runs of $M$ from its initial configuration: [data words](register-automata-on-data-words.md) whose letters, read without data values, spell $p_n \delta_n \mathrm{enc}(u_n) \cdots p_1 \delta_1 \mathrm{enc}(u_1)\, p_0\, \mathrm{enc}(u_0)$ for a run $(q_0, \mathbf 0) = (p_0, u_0) \xrightarrow{\delta_1} \cdots \xrightarrow{\delta_n} (p_n, u_n)$ with $\mathrm{enc}(u) = c_1^{u(c_1)} \cdots c_4^{u(c_4)}$, whose data values are distinct within each block $\mathrm{enc}(u_i)$, and whose occurrences of each counter in $\mathrm{enc}(u_i)$ are matched, by data value, with occurrences in $\mathrm{enc}(u_{i-1})$ as the operation of $\delta_i$ prescribes. Let $A$ be a nondeterministic one-register register automaton with $L(A)$ the complement of $L_M$. Then $\mathrm{Reach}(M)$ is finite if and only if some deterministic register automaton recognizes $L(A)$.

## Depends on

- [Lossy counter machines](../../../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md)
- [Register automata on data words](register-automata-on-data-words.md)

## Proof depends on

None.

## Expansion

- Define the matching relation that the operation of a transition prescribes between the counter occurrences of two consecutive blocks (Clemente, Lasota and Piórkowski, Section 8.2.1).
- Prove that if every reachable configuration has counter sum at most $k$, then $L_M$ is recognized by a deterministic register automaton with $k$ registers (stated without proof in Clemente, Lasota and Piórkowski, proof of Lemma 8.2).
- Prove that the languages of deterministic register automata are closed under complement (stated without proof in Clemente, Lasota and Piórkowski, proof of Lemma 8.2).

## Sources

- L. Clemente, S. Lasota and R. Piórkowski, "Determinisability of register and timed automata", *Logical Methods in Computer Science* 18(2), 2022, paper 9, doi:10.46298/lmcs-18(2:9)2022; read as arXiv:2104.03690v4, <https://arxiv.org/abs/2104.03690v4>: Section 8.2.1, Lemma 8.2 and its proof.
