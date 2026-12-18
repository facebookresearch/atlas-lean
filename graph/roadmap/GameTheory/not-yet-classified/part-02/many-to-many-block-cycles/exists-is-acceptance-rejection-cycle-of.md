# Every block of a many-to-many fixed point contains an acceptance–rejection cycle

Let $W$ be
a finite set of workers and $F$ a finite set of firms, each agent $a$ with a strict preference
$P(a)$ over the subsets of the other side, $A \mathrel{R(a)} B$ meaning $A = B$ or
$A \mathrel{P(a)} B$, and $\mathrm{Ch}(S, P(a))$ the most preferred subset of $S$. Suppose every
$P(a)$ is substitutable: for all sets $S \subseteq S'$ and every $b$,
$b \in \mathrm{Ch}(S' \cup \{b\}, P(a))$ implies $b \in \mathrm{Ch}(S \cup \{b\}, P(a))$. Let $\mu$
be a matching in the fix-point set $\mathcal E(P)$: $\mu(f) = \mathrm{Ch}(U(f, \mu), P(f))$ and
$\mu(w) = \mathrm{Ch}(V(w, \mu), P(w))$ for every firm $f$ and worker $w$, where $U(f, \mu)$ is the
set of workers $w$ with $f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$ and $V(w, \mu)$ the set of
firms $f$ with $w \in \mathrm{Ch}(\mu(f) \cup \{w\}, P(f))$. Let $\langle W', F', \mu' \rangle$ be a
block of $\mu$: sets $W' \subseteq W$ and $F' \subseteq F$, not both empty, and a matching $\mu'$
such that every agent $s$ of $W' \cup F'$ has its partners in $\mu'$ within $W' \cup F'$ and
$\mu'(s) \mathrel{R(s)} \mu(s)$, and some agent $s$ of $W' \cup F'$ has
$\mu'(s) \mathrel{P(s)} \mu(s)$.

An agent $a$ wants to add $b$ if $b \in \mathrm{Ch}(\mu(a) \cup \{b\}, P(a))$. Then there are
$K \ge 1$, workers $w_0, \dots, w_K$ in $W'$ and firms $f_0, \dots, f_K$ in $F'$ with
$(w_0, f_0) = (w_K, f_K)$ such that for every $k$ with $0 \le k < K$, $w_k$ wants to add $f_k$,
$f_k$ does not want to add $w_k$, $f_k$ wants to add $w_{k+1}$, $w_{k+1}$ does not want to add
$f_k$, and the pairs $(w_k, f_k)$ and $(w_{k+1}, f_k)$ are matched by $\mu'$ and not by $\mu$: an
acceptance–rejection cycle for $\mu$ in links of $\mu'$ that are not links of $\mu$.

## Sources

- F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273, Theorem 8.2 (p. 249) (not read; unverified), stated there for finite sets of workers and firms.
