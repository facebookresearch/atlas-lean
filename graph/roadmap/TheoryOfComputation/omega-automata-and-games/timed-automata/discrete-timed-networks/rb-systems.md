# Rendezvous–broadcast systems

Each process template comes with its own number $k \ge 1$ of processes per rendezvous and its own finite set $\Sigma_{\mathrm{actn}}$ of rendezvous actions, each action $a$ with a number $k_a$ of participants, $1 \le k_a \le k$; usually $k_a = k$, and the source allows actions with fewer participants and states that its results hold with them. These give the rendezvous alphabet $\Sigma_{\mathrm{rdz}} = \{a_i : a \in \Sigma_{\mathrm{actn}},\ 1 \le i \le k_a\}$, and the problems about templates take $k$, $\Sigma_{\mathrm{actn}}$ and the numbers $k_a$ as part of their input. A *process template* $P = \langle AP, \Sigma_{\mathrm{rdz}} \cup \{b\}, S, I, R, \lambda\rangle$ is a labeled transition system with finitely many atomic propositions $AP$, a finite set $S$ of states with a set $I \subseteq S$ of initial states, a set $R \subseteq S \times (\Sigma_{\mathrm{rdz}} \cup \{b\}) \times S$ of edges, and a labeling $\lambda$ that gives each state $s$ the set $\lambda(s) \subseteq AP$ of atomic propositions true in it. Edges labeled $b$ are *broadcast edges* and the others *rendezvous edges*. The template is an *RB-template* if every state has an outgoing broadcast edge.

For an RB-template $P$ and $n \ge 1$, the *RB-system* $P^n$ has as configurations the maps $f : \{1, \ldots, n\} \to S$, which give each process $i$ its state $f(i)$; a configuration is initial if every process is in an initial state. A global transition from $f$ to $g$ is of one of two kinds, and records which kind it is and which processes take part:

- a *broadcast*, in which every process takes part: every process $i$ moves along a broadcast edge from $f(i)$ to $g(i)$;
- a *rendezvous* on an action $a \in \Sigma_{\mathrm{actn}}$ by $k_a$ distinct processes $i_1, \ldots, i_{k_a}$, which take part: each process $i_j$ moves along an edge labeled $a_j$ from $f(i_j)$ to $g(i_j)$, and every other process keeps its state.

A run consists of an initial configuration and a sequence, finite or infinite and possibly empty, of global transitions, the first starting at that configuration and each later one where the previous one ends. Along a run, the *execution* of a process $i$ is the word $\lambda(s_0)\lambda(s_1)\cdots$ over the alphabet $2^{AP}$, where $s_0$ is the initial state of process $i$ and $s_1, s_2, \ldots$ are the states it reaches, in order, at the global transitions in which it takes part. So a process that never takes part has the one-letter execution $\lambda(s_0)$, every execution is nonempty, and an execution is finite exactly when process $i$ takes part in only finitely many transitions. The system $P^\infty$ is the union of the systems $P^n$ over all $n \ge 1$. Its set of executions $\mathrm{exec}(P^\infty)$ consists of the executions of process $1$ along the runs of all the systems $P^n$ (every other fixed process gives the same set), and $\mathrm{exec}\text{-}\mathrm{fin}(P^\infty)$ and $\mathrm{exec}\text{-}\mathrm{inf}(P^\infty)$ are its finite and its infinite members.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science 21(2), 2025, article 27, doi:10.46298/lmcs-21(2:27)2025, read as arXiv:2310.02466v4, <https://arxiv.org/abs/2310.02466v4>, which carries the journal's page numbers: §2.1, pp. 27:6–27:7 (labeled transition systems, paths, runs and their labels), §3.1, Definitions 3.1 and 3.2, pp. 27:9–27:10 (process templates, RB-templates and RB-systems), §3.2, pp. 27:10–27:11 (rendezvous actions with fewer than $k$ participants) and §3.3, p. 27:11 (executions). The source's runs have at least one transition, and it does not define the execution of a process that never moves; its Examples 3.3 and 3.4 (p. 27:11) count such one-letter words as executions, as the page does.
