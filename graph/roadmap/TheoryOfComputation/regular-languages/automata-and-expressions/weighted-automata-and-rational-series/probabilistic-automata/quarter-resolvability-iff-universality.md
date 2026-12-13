# Universality at one half and quarter-resolvability of a super-automaton with properties C.1 to C.3

Let $\mathcal{P}$ be a [simple probabilistic automaton](simple-probabilistic-automata-based-on-an-nfa.md) over a finite alphabet $\Sigma$ with underlying NFA $\mathcal{A}$. Let $\mathcal{A}'$ be an NFA over an alphabet $\Sigma' \supseteq \Sigma$ that is a *super-automaton* of $\mathcal{A}$: the alphabet, the set of states, the set of accepting states and the set of transitions of $\mathcal{A}$ are subsets of those of $\mathcal{A}'$. Suppose that $\mathcal{A}'$ has the following three properties, in which $\mathcal{P}'$ is the simple probabilistic automaton based on $\mathcal{A}'$ (under C.1 its probabilities are forced: a lone transition from a state on a letter has probability $1$ and two such transitions have probability $\tfrac{1}{2}$ each, as in the [uniqueness of simple automata over an NFA](simple-probabilistic-automata-on-an-nfa-are-unique.md)):

- **C.1** For every state $p$ of $\mathcal{A}'$ and every $\sigma \in \Sigma'$, $\mathcal{A}'$ has at most two distinct transitions of the form $(p, \sigma, q)$.
- **C.2** If $\mathcal{A}'$ is $\tfrac{1}{4}$-resolvable, then its $\tfrac{1}{4}$-resolvable solution must be a simple probabilistic automaton, that is, every [stochastic resolver](stochastic-resolvers-and-lambda-resolvability.md) $R$ of $\mathcal{A}'$ with $L(\mathcal{P}^{\mathcal{A}'}_{R, \ge 1/4}) = L(\mathcal{A}')$ induces the automaton $\mathcal{P}'$.
- **C.3** The language $L(\mathcal{A}')$ is the disjoint union of two languages $L_{\mathrm{ext}}$ and $L_{\mathrm{ind}}$ such that
  - (a) for every $w \in L_{\mathrm{ind}}$, $\mathcal{P}'(w) \ge \tfrac{1}{4}$;
  - (b) $L_{\mathrm{ext}} = S \cdot \Sigma^*$ for a singleton set $S = \{w'\}$ of words over $\Sigma' \setminus \Sigma$, and for every $w'' = w' \cdot w$ with $w \in \Sigma^*$, $\mathcal{P}'(w'') = \tfrac{1}{2} \cdot \mathcal{P}(w)$.

Then $L(\mathcal{P}_{\ge 1/2}) = \Sigma^*$ if and only if $\mathcal{A}'$ is $\tfrac{1}{4}$-resolvable.

## Depends on

- [Stochastic resolvers and λ-resolvability](stochastic-resolvers-and-lambda-resolvability.md)
- [Simple probabilistic automata and the NFA they are based on](simple-probabilistic-automata-based-on-an-nfa.md)

## Proof depends on

- [A simple probabilistic automaton is determined by its underlying NFA](simple-probabilistic-automata-on-an-nfa-are-unique.md)

## Sources

- S. Paul, D. Purser, S. Schewe, Q. Tang, P. Totzke and D.-D. Yen, "Resolving Nondeterminism by Chance", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics (LIPIcs) 348, 2025, paper 32, doi:10.4230/LIPIcs.CONCUR.2025.32, in the numbering of the published version: Section 3, the proof sketch of Theorem 2, which defines the super-automaton and states properties C.1 to C.3 and Lemma 3 ("Let A be the underlying NFA of a given simple PFA P, and let A′ be the super-automaton of A satisfying properties C.1–C.3. Then P≥1/2 is universal iff A′ is 1/4-resolvable."), together with the paragraph between them that derives it from C.1 to C.3.
