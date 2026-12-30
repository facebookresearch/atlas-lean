# Single-tape Turing machines in the model of Dal Lago and Accattoli

In Dal Lago and Accattoli's model a Turing machine has one tape and one head. It starts on a blank cell just left of its input and stops in a designated final state, with its output on the tape to the right of the head.

**Machines.** A *machine* is a tuple $\mathcal M = (\Sigma_\Box, Q, q_{in}, q_{fin}, \delta)$, where:

- $\Sigma = \{a_1, \dots, a_n\}$ is a finite alphabet, $\Box \notin \Sigma$ is the *blank* and $\Sigma_\Box = \Sigma \cup \{\Box\}$;
- $Q$ is a finite set of *states*, with an *initial state* $q_{in} \in Q$ and a *final state* $q_{fin} \in Q$;
- $\delta : Q \times \Sigma_\Box \rightharpoonup Q \times \Sigma_\Box \times \{\leftarrow, \rightarrow, \downarrow\}$ is a partial *transition function*, defined on $(q, a)$ exactly when $q \ne q_{fin}$.

**Configurations and transitions.** A *configuration* is a quadruple $(u, a, v, q) \in \Sigma_\Box^* \times \Sigma_\Box \times \Sigma_\Box^* \times Q$. Here $u$ is the tape to the left of the head, read from left to right, $a$ is the symbol under the head, $v$ is the tape to the right of the head and $q$ is the state. A configuration is *final* when its state is $q_{fin}$, and then it has no successor. Otherwise let $\delta(q, a) = (q', b, d)$. Then $(u, a, v, q)$ has exactly one successor, which is:

- $(u, b, v, q')$ if $d = {\downarrow}$;
- $(u_0, c, b v, q')$ if $d = {\leftarrow}$ and $u = u_0 c$ with $c \in \Sigma_\Box$, and $(\varepsilon, \Box, b v, q')$ if $d = {\leftarrow}$ and $u = \varepsilon$;
- $(u b, c, v_0, q')$ if $d = {\rightarrow}$ and $v = c v_0$ with $c \in \Sigma_\Box$, and $(u b, \Box, \varepsilon, q')$ if $d = {\rightarrow}$ and $v = \varepsilon$.

So the head writes $b$, then moves, and a move past either end of the recorded tape reads a fresh blank. Write $C \rightsquigarrow D$ when $D$ is the successor of $C$. The *run* from a configuration $C$ is the sequence $C = C_0 \rightsquigarrow C_1 \rightsquigarrow \cdots$, which is finite exactly when it reaches a final configuration.

**Computing a function.** For $s \in \Sigma^*$, the *initial configuration* is $C_{in}(s) = (\varepsilon, \Box, s, q_{in})$, and a *final configuration for* $s$ is any configuration $(u, a, s, q_{fin})$ with $u \in \Sigma_\Box^*$ and $a \in \Sigma_\Box$. The machine *computes* $f : \Sigma^* \to \Sigma^*$ *in time* $g : \mathbb N \to \mathbb N$ if, for every $s \in \Sigma^*$, the run from $C_{in}(s)$ reaches, after exactly $g(|s|)$ transitions, a final configuration for $f(s)$.

**Time and space bounds.** The *size* of a configuration $(u, a, v, q)$ is $|u| + 1 + |v|$, the number of tape cells it records. For $T, S : \mathbb N \to \mathbb N$, the machine computes $f$ *in time $T$ and space $S$* if, for every $s \in \Sigma^*$, the run from $C_{in}(s)$ reaches a final configuration for $f(s)$ after at most $T(|s|)$ transitions, and every configuration of that run has size at most $S(|s|)$. These bounds are fixed on this page. They are taken per input, as in Forster, Kunze and Roth's definition of computing a function with a term in time $T$ and space $S$ (p. 3), and they are how this page reads the hypothesis of the [simulation by weak call-by-value terms](weak-call-by-value-terms-simulate-single-tape-turing-machines-with-linear-overhead.md), whose Theorem 23 assumes a machine running in time $T$ and space $S$ and bounds the time and space of the simulating term. Dal Lago and Accattoli define only computing in an exact time $g$, and Forster, Kunze and Roth do not spell out the time or space of a Turing machine.

## Depends on

None.

## Proof depends on

None.

## Sources

- U. Dal Lago and B. Accattoli, *Encoding Turing Machines into the Deterministic Lambda-Calculus*, [arXiv:1711.10078v1](https://arxiv.org/abs/1711.10078v1), 2017: the definitions of machines, configurations, the example transition, initial and final configurations and computing a function in time $g$ (Section 5, p. 9), the form $(u, a, s, q_{fin})$ of a final configuration for $s$ in the proof of Lemma 5.2 (p. 11), and the remaining transitions as they appear in the four cases of the proof of Lemma 5.3 (pp. 12–14). The source is an unrefereed preprint.
- Y. Forster, F. Kunze and M. Roth, *The Weak Call-By-Value λ-Calculus is Reasonable for Both Time and Space*, [arXiv:1902.07515v1](https://arxiv.org/abs/1902.07515v1), 2019: the per-input definition of computing a function with a term in time $T$ and space $S$ (p. 3), and the hypothesis of Theorem 23 (p. 13). Published in Proc. ACM Program. Lang. 4 (POPL), Article 27, 2020; numbering and pages were checked in arXiv v1 only.
