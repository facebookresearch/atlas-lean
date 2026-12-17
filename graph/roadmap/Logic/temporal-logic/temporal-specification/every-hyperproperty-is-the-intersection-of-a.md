# Every hyperproperty is the intersection of a hypersafety and a hyperliveness property

Take as traces all infinite sequences of states from a fixed nonempty set. Every hyperproperty (a set of sets of traces) is the intersection of a hypersafety property and a hyperliveness property. Every hypersafety property is subset-closed: if a system $T$ satisfies it, so does every $T' \subseteq T$. Consequently generalized noninterference (defined below) is not a hypersafety property when two different sequences of high inputs and two different sequences of low events occur among the traces in all four combinations: it is then not subset-closed.

## Depends on

- [Hyperproperty](hyperproperty.md)
- [Hypersafety](is-hypersafety.md)
- [Hyperliveness](is-hyperliveness.md)

## Proof depends on

None.

## Expansion

This page becomes ready once these prerequisites are stated:

- Safety-liveness decomposition (proof prerequisite)

Terms for the steps: $\mathrm{Prop}$ is the set of all sets of infinite traces (Clarkson and Schneider, 2010, §2.1). An observation is a finite set of finite traces, and for sets of traces $T, T'$ the prefix relation $T \le T'$ holds when every trace in $T$ is a prefix of some trace in $T'$ (§3). So a [hyperproperty](hyperproperty.md) $L$ is [hyperliveness](is-hyperliveness.md) when every observation $M$ satisfies $M \le T'$ for some $T' \in L$ (§5). A hyperproperty is subset-closed when it contains every subset of each of its members (§2.6).

- Prove that every [hypersafety](is-hypersafety.md) hyperproperty is subset-closed (Clarkson and Schneider, 2010, Theorem 1).
- Define generalized noninterference as the set of trace properties $T$ such that for all $t_1, t_2 \in T$ some $t_3 \in T$ has the same high inputs as $t_1$ and the same low events as $t_2$ (Clarkson and Schneider, 2010, §2.3).
- Prove that generalized noninterference is not subset-closed (Clarkson and Schneider, 2010, §3) when there are four traces $t_{ij}$, $i, j \in \{0, 1\}$, with high inputs $H_i$ and low events $L_j$, where $H_0 \ne H_1$ and $L_0 \ne L_1$: the set of all four belongs to it, but $\{t_{00}, t_{11}\}$ does not, because it has no trace with high inputs $H_0$ and low events $L_1$. For example, let the states be the pairs $(i, j)$ of a high input bit and a low event bit, and let $t_{ij}$ be the constant trace with state $(i, j)$. If all traces have the same high inputs, or all have the same low events, every set of traces belongs to it.
- Define, for a hyperproperty $P$, $\mathrm{Safe}(P)$ as the set of trace properties $T$ such that every observation $M \le T$ satisfies $M \le T'$ for some $T' \in P$ (Clarkson and Schneider, 2010, proof of Theorem 5).
- Prove that $\mathrm{Safe}(P)$ is hypersafety (Clarkson and Schneider, 2010, proof of Theorem 5).
- Define $\mathrm{Live}(P)$ as $P \cup (\mathrm{Prop} \setminus \mathrm{Safe}(P))$ (Clarkson and Schneider, 2010, proof of Theorem 5).
- Prove that $\mathrm{Live}(P)$ is hyperliveness, for a nonempty set of states, over which every finite trace is a prefix of an infinite one (Clarkson and Schneider, 2010, proof of Theorem 5).
- Prove that $P \subseteq \mathrm{Safe}(P)$ (Clarkson and Schneider, 2010, proof of Theorem 5).
- Prove that $\mathrm{Safe}(P) \cap \mathrm{Live}(P) = P$ (Clarkson and Schneider, 2010, proof of Theorem 5).

## Sources

- M. R. Clarkson and F. B. Schneider, "Hyperproperties", *Journal of Computer Security* 18(6):1157–1210, 2010, Sections 2.5, 2.6 and 4, Theorem 1 (hypersafety properties are subset closed) and Theorem 5 (decomposition), <https://www.cs.cornell.edu/fbs/publications/Hyperproperties.pdf>
