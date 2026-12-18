# Setwise stable and bargaining-set matchings are fixed points

In a many-to-many matching
market with a finite set $W$ of workers, a finite set $F$ of firms and strict preferences $P$, where
$A \mathrel{P(s)} B$ says that agent $s$ prefers the set of partners $A$ to $B$ and
$\mathrm{Ch}(S, P(s))$ is the most preferred subset of $S$, let $\mathcal E(P)$ be the fix-point set
of the operator $T$ on pre-matchings, where a pre-matching $\nu$ gives each firm $f$ a set $\nu(f)$
of workers and each worker $w$ a set $\nu(w)$ of firms, with no consistency asked:
$(T\nu)(f) = \mathrm{Ch}(U(f, \nu), P(f))$ and $(T\nu)(w) = \mathrm{Ch}(V(w, \nu), P(w))$, where
$U(f, \nu)$ is the set of workers $w$ with $f \in \mathrm{Ch}(\nu(w) \cup \{f\}, P(w))$ and
$V(w, \nu)$ the set of firms $f$ with $w \in \mathrm{Ch}(\nu(f) \cup \{w\}, P(f))$; a matching $\mu$
is read as the pre-matching of its sets of partners. A matching $\mu$ is individually rational if
$\mu(s) = \mathrm{Ch}(\mu(s), P(s))$ for every agent $s$. An objection to $\mu$ is a triple
$\langle W', F', \mu' \rangle$ of finite sets $W' \subseteq W$ and $F' \subseteq F$, with
$W' \cup F' \ne \emptyset$, and a matching $\mu'$ such that every $s \in W' \cup F'$ has
$\mu'(s) \setminus \mu(s) \subseteq W' \cup F'$ and $\mu'(s) \mathrel{P(s)} \mu(s)$. It is a setwise
block if moreover $\mu'(s) = \mathrm{Ch}(\mu'(s), P(s))$ for every such $s$, and a counterobjection
to it is an objection $\langle W'', F'', \mu'' \rangle$ to $\mu'$ with $W'' \subseteq W'$ and
$F'' \subseteq F'$. Let $\mathrm{SW}(P)$ be the set of individually rational matchings with no
setwise block, and $\mathcal B(P)$ the bargaining set, the set of individually rational matchings
every objection to which has a counterobjection. Then, for arbitrary strict preferences,
$\mathrm{SW}(P) \subseteq \mathcal E(P)$ and $\mathcal B(P) \subseteq \mathcal E(P)$.

## Sources

- F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273, Section 6.2, the first statement of Theorem 6.4 on p. 246, and Section 12, Lemmas 12.1 and 12.2 with their proofs on pp. 262–263 (not read; unverified), which are stated there for finite sets of workers and firms with strict preferences over sets of partners.
