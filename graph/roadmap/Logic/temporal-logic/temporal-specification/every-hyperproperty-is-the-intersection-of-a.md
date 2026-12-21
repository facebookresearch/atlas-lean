# Every hyperproperty is the intersection of a hypersafety and a hyperliveness property

Over a fixed set of infinite traces, every hyperproperty (a set of sets of traces) is the intersection of a hypersafety property and a hyperliveness property. Every hypersafety property is subset-closed: if a system $T$ satisfies it, so does every $T' \subseteq T$; consequently generalized noninterference, which is not subset-closed, is not a hypersafety property.

## Depends on

- [Hyperproperties, hypersafety and k-safety](hyperproperties-hypersafety-and-k-safety.md)

## Proof depends on

None.

## Expansion

This page becomes ready once these prerequisites are stated:

- Safety-liveness decomposition (proof prerequisite)

- Define $\mathrm{Prop}$ as the set of all sets of infinite traces (Clarkson and Schneider, 2010, §2.1).
- Define an observation as a finite set of finite traces (Clarkson and Schneider, 2010, §3).
- Define, for sets of traces $T, T'$, the prefix relation $T \le T'$ to hold when every trace in $T$ is a prefix of some trace in $T'$ (Clarkson and Schneider, 2010, §3).
- Define a [hyperproperty](hyperproperties-hypersafety-and-k-safety.md) $L$ to be hyperliveness when every observation $M$ satisfies $M \le T'$ for some $T' \in L$ (Clarkson and Schneider, 2010, §5).
- Define a hyperproperty to be subset-closed when it contains every subset of each of its members (Clarkson and Schneider, 2010, §2.6).
- Prove that every [hypersafety](hyperproperties-hypersafety-and-k-safety.md) hyperproperty is subset-closed (Clarkson and Schneider, 2010, Theorem 1).
- Define generalized noninterference as the set of trace properties $T$ such that for all $t_1, t_2 \in T$ some $t_3 \in T$ has the same high inputs as $t_1$ and the same low events as $t_2$ (Clarkson and Schneider, 2010, §2.3).
- Prove that generalized noninterference is not subset-closed (Clarkson and Schneider, 2010, §3).
- Define, for a hyperproperty $P$, $\mathrm{Safe}(P)$ as the set of trace properties $T$ such that every observation $M \le T$ satisfies $M \le T'$ for some $T' \in P$ (Clarkson and Schneider, 2010, proof of Theorem 5).
- Prove that $\mathrm{Safe}(P)$ is hypersafety (Clarkson and Schneider, 2010, proof of Theorem 5).
- Define $\mathrm{Live}(P)$ as $P \cup (\mathrm{Prop} \setminus \mathrm{Safe}(P))$ (Clarkson and Schneider, 2010, proof of Theorem 5).
- Prove that $\mathrm{Live}(P)$ is hyperliveness (Clarkson and Schneider, 2010, proof of Theorem 5).
- Prove that $P \subseteq \mathrm{Safe}(P)$ (Clarkson and Schneider, 2010, proof of Theorem 5).
- Prove that $\mathrm{Safe}(P) \cap \mathrm{Live}(P) = P$ (Clarkson and Schneider, 2010, proof of Theorem 5).

## Sources

- M. R. Clarkson and F. B. Schneider, "Hyperproperties", *Journal of Computer Security* 18(6):1157–1210, 2010, Sections 2.5, 2.6 and 4, Theorem 1 (hypersafety properties are subset closed) and Theorem 5 (decomposition), <https://www.cs.cornell.edu/fbs/publications/Hyperproperties.pdf>
