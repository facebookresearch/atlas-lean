# Equivalence of residual nominal automata is undecidable

No algorithm decides whether two given residual nominal automata accept the same language.

**Proposition.** Equivalence of [residual nominal automata](is-residual.md) is undecidable:
given residual nominal automata $\mathcal{A}_1, \mathcal{A}_2$, it is undecidable whether $\mathcal{L}(\mathcal{A}_1) = \mathcal{L}(\mathcal{A}_2)$.
The result also holds within the class of non-guessing automata. The proof (Proposition 5.3 of the source) reduces universality of nondeterministic nominal automata, not of residual ones, which is decidable: from $\mathcal{A}$ it builds two residual automata that are equivalent exactly when $\mathcal{L}(\mathcal{A}) = \Sigma^*$.

This contrasts with universality, which is decidable for residual nominal automata; equivalence of nondeterministic nominal
automata is undecidable as well, and the result shows that residuality does not restore decidability.

## Depends on

- [Nondeterministic nominal automaton](nominal-automata-and-residual-nominal-automata.md)
- [Language of a nominal automaton](language.md)
- [Residual nominal automaton](is-residual.md)
- [Non-guessing nominal automaton](is-non-guessing.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of nominal automata is undecidable](not-tm2-decidable-universal.md)
- [Universality is undecidable even for non-guessing nominal automata](not-tm2-decidable-universal-of-is-non-gu.md)

## Expansion

The proof reduces the universality problem for nondeterministic nominal automata, which is undecidable (cited in Moerman and Sammartino from M. Bojańczyk (2019) (not read; unverified)). For the general class, Construction 5.2 of Moerman and Sammartino starts from an automaton $\mathcal{A} = (\Sigma, Q, I, F, \delta)$, extends the alphabet with two fresh symbols $\underline{q}$ and $q$ per state, and builds two residual automata: $\mathcal{A}_{\mathrm{anc}}$ adds initial states $\underline{q}$ with transitions $\underline{q} \xrightarrow{\underline{q}} \underline{q}$ and $\underline{q} \xrightarrow{q} q$ so every state is anchored, and $\mathcal{A}_\top$ drops the original initial states and adds an initial accepting state $\top$ with a loop on every letter of $\Sigma$ (handling the degenerate case $\Sigma = \emptyset$ directly, since then universality reduces to $I \cap F \neq \emptyset$). Then $\mathcal{L}(\mathcal{A}_{\mathrm{anc}}) \cap \Sigma^* = \mathcal{L}(\mathcal{A})$, $\mathcal{L}(\mathcal{A}_\top) \cap \Sigma^* = \Sigma^*$, and corresponding states accept the same languages, so $\mathcal{A}$ is universal if and only if $\mathcal{A}_{\mathrm{anc}}$ and $\mathcal{A}_\top$ are equivalent.

Construction 5.2 as stated does not establish the reduction within the class of non-guessing automata: it places every tagged state $\underline{q}$ ($q \in Q$) in the initial set, and tagging preserves support ($\mathrm{supp}(\underline{q}) = \mathrm{supp}(q)$), so any state $q \in Q$ with nonempty support (for instance, a state storing an atom after reading a letter) produces an initial state with nonempty support. An expansion for the non-guessing claim must repair the anchoring construction and prove the resulting obligations rather than reusing Construction 5.2 unchanged:

- replace the family of initial states $\{\underline{q} : q \in Q\}$ with an empty-support anchoring mechanism that introduces no initial states of nonempty support and no guessing transitions (for example, a single fresh empty-support initial non-accepting state $s_0$ with an empty-support loop letter $\bot$ and transitions $(s_0, \bot, s_0)$ and $(s_0, q, q)$ for $q \in Q$, where $\mathrm{supp}(q) \subseteq \mathrm{supp}(s_0) \cup \mathrm{supp}(q)$);
- construct the repaired automata effectively on encoded nominal automata, including the $\Sigma = \emptyset$ case;
- prove that when $\mathcal{A}$ is non-guessing, both constructed automata are residual and non-guessing, and are equivalent if and only if $\mathcal{L}(\mathcal{A}) = \Sigma^*$;
- transfer undecidability from universality of general and non-guessing nominal automata via the computable many-one reductions.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, doi:10.46298/lmcs-18(1:29)2022; numbering of the version arXiv:1910.11666v7: Proposition 5.3 with its proof, Construction 5.2, Proposition 5.1 (universality of residual automata) and the remark after Proposition 5.4 on non-guessing automata.
