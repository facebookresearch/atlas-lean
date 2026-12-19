# The Blair core of many-to-many matching

Let $W$ be a set of workers and $F$ a set of
firms, where each agent $a$ has a strict preference $P(a)$ over the finite sets of its possible
partners, a strict total order. For an agent $a$ and finite sets $A, D$ of possible partners of
$a$, write $A \succeq^B_a D$ if $A = D$ or $A = \mathrm{Ch}(A \cup D, P(a))$, the most preferred
subset of $A \cup D$, and $A \succ^B_a D$ if moreover $A \ne D$. Let $\mu$ be a matching, giving
every worker $w$ a finite set $\mu(w)$ of firms and every firm $f$ a finite set $\mu(f)$ of
workers, with $f \in \mu(w)$ if and only if $w \in \mu(f)$. A Blair block of $\mu$ is a triple
$\langle W', F', \hat\mu \rangle$ of a finite set $W' \subseteq W$, a finite set $F' \subseteq F$
and a matching $\hat\mu$, with $W' \cup F' \ne \emptyset$, such that every $s \in W' \cup F'$ has
$\hat\mu(s) \subseteq W' \cup F'$ and $\hat\mu(s) \succeq^B_s \mu(s)$, and some
$s \in W' \cup F'$ has $\hat\mu(s) \succ^B_s \mu(s)$. The matching $\mu$ is in the Blair core if
it has no Blair block: the Blair core is the core defined with Blair's relations $\succeq^B_s$ in
place of the agents' preferences.

## Sources

- introduced here, for the Blair core $C(P^B)$ of F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273 (not read; unverified), Section 4.4 (p. 243), with the blocks and the core of Definitions 3.2 and 3.3 (p. 241), which are stated there for finite sets of workers and firms.
