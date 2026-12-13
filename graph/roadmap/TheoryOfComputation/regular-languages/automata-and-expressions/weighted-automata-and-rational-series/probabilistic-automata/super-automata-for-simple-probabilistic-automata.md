# Super-automata with properties C.1 to C.3 for simple probabilistic automata

This node covers the construction behind the undecidability of $\tfrac{1}{4}$-resolvability: from a simple probabilistic automaton $\mathcal{P}$ over a finite alphabet $\Sigma$, with underlying NFA $\mathcal{A}$, compute a super-automaton $\mathcal{A}'$ of $\mathcal{A}$ over an alphabet $\Sigma' \supseteq \Sigma$ that has the properties C.1, C.2 and C.3 of the [lemma relating universality at one half to quarter-resolvability](quarter-resolvability-iff-universality.md), at least when $L(\mathcal{A}) = \Sigma^*$; the case that $\mathcal{A}$ is not universal is decided separately, since [universality of NFAs is decidable](../../decision-problems-for-finite-automata/universality-of-finite-automata-is-pspace-complete.md).

It is a node still to break down: the construction is an exposition of what the source sketches, not a statement of a result.

## Depends on

- [Stochastic resolvers and λ-resolvability](stochastic-resolvers-and-lambda-resolvability.md)
- [Simple probabilistic automata and the NFA they are based on](simple-probabilistic-automata-based-on-an-nfa.md)
- [Universality at one half and quarter-resolvability of a super-automaton with properties C.1 to C.3](quarter-resolvability-iff-universality.md)

## Expansion

The published proof sketch builds $\mathcal{A}'$ from two sub-automata and an auxiliary deterministic automaton: an automaton $\mathcal{A}_{\mathrm{ind}}$ for the language $L_{\mathrm{ind}}$ of C.3, which depends only on the numbers of states and transitions of $\mathcal{A}$ and forces the probabilities of the nondeterministic choices of a $\tfrac{1}{4}$-resolver to be $\tfrac{1}{2}$ (C.2); a super-automaton $\mathcal{A}_{\mathrm{ext}}$ of $\mathcal{A}$ for the language $L_{\mathrm{ext}} = S \cdot \Sigma^*$ of C.3, with the new transitions of the published Figure 6, which are added to $\mathcal{A}'$ for the nondeterministic transitions of $\mathcal{A}$ and not to $\mathcal{A}_{\mathrm{ext}}$ (for otherwise they would add words to $L_{\mathrm{ext}}$); and a deterministic automaton $\mathcal{A}_{\mathrm{extra}}$ that gives the words introduced by those transitions probability at least $\tfrac{1}{4}$ (C.3a). A good expansion states $\mathcal{A}'$ by its states, its transitions and its alphabet $\Sigma' \supseteq \Sigma$, for a given automaton over any finite alphabet $\Sigma$, and proves C.1, C.2 and C.3 in separate pages, each from the exact passages of a source that settles it, taking care that the published proof is a sketch, that the extended version is an unrefereed preprint whose statement of C.3a has the bound $\tfrac{1}{2}$ where the published paper has $\tfrac{1}{4}$, and that the published sketch fixes $\Sigma = \{a, b\}$ without loss of generality.

## Sources

- S. Paul, D. Purser, S. Schewe, Q. Tang, P. Totzke and D.-D. Yen, "Resolving Nondeterminism by Chance", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics (LIPIcs) 348, 2025, paper 32, doi:10.4230/LIPIcs.CONCUR.2025.32, in the numbering of the published version: Section 3, the proof sketch of Theorem 2 with Lemma 3, Figures 3 to 8 and the paragraphs on $\mathcal{A}_{\mathrm{ind}}$, $\mathcal{A}_{\mathrm{ext}}$ and $\mathcal{A}_{\mathrm{extra}}$.
- The extended version, arXiv:2504.10234v2, <https://arxiv.org/abs/2504.10234v2>, an unrefereed preprint: Section 3, the proof of Theorem 3.2 (the construction with its sub-automata and the proofs of C.1 to C.3).
