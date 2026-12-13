# A simple probabilistic automaton is determined by its underlying NFA

Let $\mathcal{A}$ be an NFA over an alphabet $\Sigma$ such that for every state $p$ and every letter $\sigma \in \Sigma$ there are at most two distinct transitions of the form $(p, \sigma, q)$. Then there is at most one [simple probabilistic automaton](simple-probabilistic-automata-based-on-an-nfa.md) based on $\mathcal{A}$.

In it, a transition $(p, \sigma, q)$ has probability $1$ if it is the only transition from $p$ on $\sigma$, and probability $\tfrac{1}{2}$ if there is a second transition $(p, \sigma, q')$ with $q' \ne q$, which also has probability $\tfrac{1}{2}$.

## Depends on

- [Simple probabilistic automata and the NFA they are based on](simple-probabilistic-automata-based-on-an-nfa.md)

## Sources

- S. Paul, D. Purser, S. Schewe, Q. Tang, P. Totzke and D.-D. Yen, "Resolving Nondeterminism by Chance", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics (LIPIcs) 348, 2025, paper 32, doi:10.4230/LIPIcs.CONCUR.2025.32, in the numbering of the published version: Section 3, the paragraph after Theorem 2: "For a simple PFA, the structure of its underlying NFA uniquely determines the probabilities on its transitions: for each state q and letter σ, there are either one or two outgoing transitions from q labelled with σ; if there is one transition it must have probability 1 and if there are two, each must have probability 1/2."
- the extended version, arXiv:2504.10234v2, <https://arxiv.org/abs/2504.10234v2>, an unrefereed preprint: Lemma 3.4 with its proof, which states and proves the claim above for an NFA with at most two transitions on each state and letter.
