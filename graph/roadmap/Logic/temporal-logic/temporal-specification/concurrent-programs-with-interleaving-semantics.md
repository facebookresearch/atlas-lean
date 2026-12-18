# Concurrent programs with interleaving semantics

A *concurrent program* $P$ consists of $n$ concurrent processes $P_1, \dots, P_n$, where each process $P_i$ is described by a transition system $D_i = \langle AP_i, AC_i, S_i, \Delta_i, s_i^0, L_i \rangle$ comprising a set $AP_i$ of atomic propositions, an action alphabet $AC_i$, a finite set $S_i$ of states, a transition relation $\Delta_i \subseteq S_i \times AC_i \times S_i$, an initial state $s_i^0 \in S_i$, and a labeling function $L_i : S_i \to 2^{AP_i}$. The atomic-proposition sets $AP_1, \dots, AP_n$ are required to be pairwise disjoint.

Under *interleaving semantics* synchronizing on shared actions, the *product* of $P_1, \dots, P_n$ is the transition system $D = \langle AP, AC, S, \Delta, s^0, L \rangle$ defined by:

- $AP = \bigcup_{1 \le i \le n} AP_i$ and $AC = \bigcup_{1 \le i \le n} AC_i$;
- $S = \prod_{1 \le i \le n} S_i$, writing $s[i]$ for the $i$-th component of $s \in S$;
- $\langle s, a, s' \rangle \in \Delta$ iff for all $1 \le i \le n$ with $a \in AC_i$ we have $\langle s[i], a, s'[i] \rangle \in \Delta_i$, and for all $1 \le i \le n$ with $a \notin AC_i$ we have $s[i] = s'[i]$;
- $s^0 = \langle s_1^0, \dots, s_n^0 \rangle$;
- $L(s) = \bigcup_{1 \le i \le n} L_i(s[i])$ for every $s \in S$.

Restricting $D$ to the states reachable from $s^0$ gives the *global transition system* of $P$. The complexity of model checking concurrent programs is measured in the sizes of $P_1, \dots, P_n$ together with the length of the formula; the *program complexity* in the sizes of the processes alone, the formula being fixed.

## Sources

- O. Kupferman, M. Y. Vardi and P. Wolper, "An Automata-Theoretic Approach to Branching-Time Model Checking", *Journal of the ACM* 47(2), 2000, pp. 312–360, doi:[10.1145/333979.333987](https://doi.org/10.1145/333979.333987); read in the repository copy at ORBi (dated 23 August 1999), <https://orbi.uliege.be/bitstream/2268/30712/2/KVW-JACM2000.pdf> (whose page numbers are used): Section 6, pp. 46–47.
