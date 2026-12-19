# Residuality of nominal automata is undecidable

No algorithm decides whether a given nondeterministic nominal automaton is residual, that is, whether each of its states accepts a
derivative of the language of the automaton.

**Proposition.** Given a nondeterministic [nominal automaton](nominal-automata-and-residual-nominal-automata.md) $\mathcal{A}$, it is
undecidable whether $\mathcal{A}$ is residual. The result also holds within the class of non-guessing automata.

So residuality, a semantic property, cannot be characterized syntactically; this is why the source values learning algorithms that
produce automata which are residual by construction. For ordinary nondeterministic finite automata checking residuality is
[PSPACE](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)-complete (Denis, Lemay and Terlutte).

## Depends on

- [Nondeterministic nominal automaton](nominal-automata-and-residual-nominal-automata.md)
- [Residual nominal automaton](is-residual.md)
- [Non-guessing nominal automaton](is-non-guessing.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of nominal automata is undecidable](not-tm2-decidable-universal.md)
- [Universality is undecidable even for non-guessing nominal automata](not-tm2-decidable-universal-of-is-non-gu.md)

## Expansion

For the general class, the proof reduces the universality problem for nondeterministic nominal automata, which is undecidable. From $\mathcal{A}$ take the anchored automaton $\mathcal{A}_{\mathrm{anc}}$ of Construction 5.2 (as in the equivalence proof), extend the alphabet with two fresh empty-support symbols $\natural$ and $\#$, and add empty-support states $x, y$ (initial) and $z$ (final), with transitions $x \xrightarrow{\natural} z$, $x \xrightarrow{\#} x$, $y \xrightarrow{\#} y$, $z \xrightarrow{a} z$ for $a \in \Sigma$, and $y \xrightarrow{\natural} q$ for each initial state $q$ of $\mathcal{A}$. All states except possibly $y$ accept derivatives of the language: each state of $\mathcal{A}_{\mathrm{anc}}$ is anchored, $\mathcal{L}(z) = \Sigma^* = \natural^{-1}\mathcal{L}(\mathcal{A}')$, and $\mathcal{L}(x) = \#^*\natural\Sigma^* = \#^{-1}\mathcal{L}(\mathcal{A}')$. For $\mathcal{A}$ with nonempty language, $y$ accepts a derivative if and only if $\mathcal{L}(y) = \mathcal{L}(x)$, which holds if and only if $\mathcal{L}(\mathcal{A}) = \Sigma^*$.

Automata with empty language are not universal and are settled before forming $\mathcal{A}'$ because emptiness of nondeterministic nominal automata is decidable by finite state-orbit reachability: since $I$, $F$, and $\delta$ are equivariant, reachability from $I$ is invariant under $\mathrm{Perm}(\mathbb{A})$, so the reachable states form a union of $\mathrm{Perm}(\mathbb{A})$-orbits of $Q$. Moreover, an orbit $O'$ is reachable in one step from an orbit $O$ if and only if there exist $q \in O$, $a \in \Sigma$, and $q' \in O'$ with $(q, a, q') \in \delta$ (by transitivity of the group action on $O$ and equivariance of $\delta$, any single witness edge implies every $q \in O$ has a transition into $O'$). Hence $\mathcal{L}(\mathcal{A}) \neq \emptyset$ if and only if some orbit contained in $F$ is reachable from some orbit contained in $I$ in this finite directed graph on the finitely many state orbits of $Q$, which is decidable on encoded nominal automata by checking, for each transition entry $(i, j, k', p)$ with in-range orbit indices $i, k' < |o|$ and $j < |\sigma|$, whether $p$ has length $\dim(o_i) + \dim(\sigma_j) + \dim(o_{k'})$ with pairwise distinct entries in each of the three slices (so injective tuples realizing $p$ exist over the infinite set $\mathbb{A}$) and running finite reachability from $I_{\mathrm{idx}}$ to $F_{\mathrm{idx}}$.

Construction 5.2 as stated does not establish the reduction within the class of non-guessing automata: in $\mathcal{A}_{\mathrm{anc}}$, every tagged state $\underline{q}$ ($q \in Q$) is made initial, and tagging preserves support ($\mathrm{supp}(\underline{q}) = \mathrm{supp}(q)$), so any state $q \in Q$ with nonempty support (for instance, a state storing an atom after reading a letter) yields an initial state with nonempty support in $\mathcal{A}'$. (The added states $x, y, z$ have empty support and the transitions $(y, \natural, q)$ for $q \in I$ preserve non-guessing whenever $\mathcal{A}$ is non-guessing.) An expansion must therefore supply and verify the following obligations rather than reusing Construction 5.2 unchanged:

- prove decidability of emptiness for encoded nominal automata via the finite state-orbit reachability argument above (to separate $\mathcal{L}(\mathcal{A}) = \emptyset$ before the reduction);
- replace the initial states $\{\underline{q} : q \in Q\}$ of $\mathcal{A}_{\mathrm{anc}}$ with an empty-support anchoring mechanism that introduces no initial states of nonempty support and no guessing transitions (for example, a single fresh empty-support initial non-accepting state $s_0$ with an empty-support loop letter $\bot$ and transitions $(s_0, \bot, s_0)$ and $(s_0, q, q)$ for $q \in Q$);
- construct $\mathcal{A}'$ effectively on encoded nominal automata, prove that when $\mathcal{A}$ is non-guessing the repaired $\mathcal{A}'$ is non-guessing, and prove that for nonempty $\mathcal{L}(\mathcal{A})$, $\mathcal{A}'$ is residual if and only if $\mathcal{L}(\mathcal{A}) = \Sigma^*$ (checking that no word starting outside $\#^*$ yields a derivative containing $\natural u$ for $u \in \mathcal{L}(\mathcal{A})$);
- transfer undecidability from universality of general and non-guessing nominal automata via the computable many-one reductions.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, doi:10.46298/lmcs-18(1:29)2022; numbering of the version arXiv:1910.11666v7: Proposition 5.4 with its proof and the remark after it on non-guessing automata.
