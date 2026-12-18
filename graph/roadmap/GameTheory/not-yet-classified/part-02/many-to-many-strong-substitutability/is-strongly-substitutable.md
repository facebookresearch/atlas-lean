# Strongly substitutable preference

In a many-to-many matching market, let $P(a)$ be the
preference of an agent $a$: a strict total order on the finite sets of possible partners of $a$,
where $S' \mathrel{P(a)} S$ says that $a$ prefers $S'$ to $S$, and let $\mathrm{Ch}(S, P(a))$ be
the most preferred subset of $S$. The preference $P(a)$ is *strongly substitutable* if, for all
sets $S, S'$ of possible partners of $a$ with $S' \mathrel{P(a)} S$ and every possible partner
$b$,

$$b \in \mathrm{Ch}(S' \cup \{b\}, P(a)) \implies b \in \mathrm{Ch}(S \cup \{b\}, P(a)).$$

In words, a partner chosen when added to a better set is also chosen when added to a worse one.
Substitutability asks this only when $S \subseteq S'$. A preference profile is strongly
substitutable if every agent's preference is.

## Sources

- introduced here, for the strongly substitutable preferences of F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273 (the published version) (not read; unverified), Section 6.2, Definition 6.2 (p. 246), which is stated there for the subsets of a finite set of partners, and for preference profiles.
