# Extremal reachability probabilities

Let $M$ be a [Markov decision process](markov-decision-processes-and-adversaries.md) with finite state set $S$ and finite action set $A$. Write $\delta(s,a)$ for the successor distribution of an action $a$ enabled at $s$. An admissible [adversary](adversary.md) $\sigma$ assigns to each finite history a distribution on the actions enabled at its last state.

The required data include a family of probability measures $\Pr^\sigma_{M,s}$, one for every admissible $\sigma$ and every starting state $s \in S$, on the cylinder $\sigma$-algebra of infinite paths from $s$. The same family must serve all target sets.

Consider any legal history $\rho = s_0 a_0 s_1 \cdots a_{n-1} s_n$ with $s_0 = s$: each action $a_i \in A$ is enabled at $s_i$ and gives $s_{i+1}$ positive probability. Write $\rho_i$ for the prefix of $\rho$ through $s_i$ and $C(\rho)$ for the set of infinite paths beginning with $\rho$, including its actions. The measures must satisfy

$$\Pr^\sigma_{M,s}(C(\rho)) = \prod_{0 \le i < n} \sigma(\rho_i)(a_i)\,\delta(s_i,a_i)(s_{i+1}).$$

For $n = 0$ the empty product is $1$. For any target set $T \subseteq S$, including the empty set, $\mathit{reach}_s(T)$ is the set of infinite paths from $s$ that visit $T$ at some time, possibly time zero. It is measurable as the countable union of the cylinders of finite paths from $s$ ending in $T$. The *minimum* and *maximum reachability probabilities* are

$$\Pr^{\min}_{s}(\mathit{reach}(T)) = \inf_{\sigma} \Pr^\sigma_{M,s}(\mathit{reach}_s(T)), \qquad \Pr^{\max}_{s}(\mathit{reach}(T)) = \sup_{\sigma} \Pr^\sigma_{M,s}(\mathit{reach}_s(T)),$$

the infimum and supremum being taken over all adversaries. The *qualitative* sets are $S^0_{\min}$, $S^1_{\min}$, $S^0_{\max}$ and $S^1_{\max}$, the sets of states whose minimum, respectively maximum, reachability probability is $0$, respectively $1$.

## Sources

- V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, "Automated verification techniques for probabilistic systems", *Formal Methods for Eternal Networked Software Systems (SFM 2011)*, LNCS 6659, Springer, 2011, author copy <https://www.prismmodelchecker.org/papers/sfm11.pdf>, Section 4 (introduction) and Section 4.1.
