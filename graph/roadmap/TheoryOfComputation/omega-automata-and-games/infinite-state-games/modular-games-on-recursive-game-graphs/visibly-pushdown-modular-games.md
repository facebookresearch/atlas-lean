# The complexity of visibly pushdown modular games

Let $G$ be a [recursive game graph](modular-games-on-recursive-game-graphs.md) over a set $AP$ of atomic propositions, with labelling $\eta$, and let $\Sigma = 2^{AP}$. The word of a play $s_0 s_1 \cdots$ of $G$, with $s_i = (\alpha_i, u_i)$, is the infinite word $(\eta(u_0), t_0)(\eta(u_1), t_1) \cdots$ over $\hat\Sigma = \Sigma \times \{\mathit{call}, \mathit{ret}, \mathit{int}\}$, where $t_i$ is $\mathit{call}$ if $u_i$ is a call, $\mathit{ret}$ if $u_i$ is a return and $\mathit{int}$ otherwise. A [visibly pushdown automaton](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/visibly-pushdown-automata.md) $P = (Q, Q_0, \hat\Sigma, \Gamma \cup \{\gamma_\bot\}, \delta, F)$ over $\hat\Sigma$, with a finite set $Q$ of states, initial states $Q_0 \subseteq Q$, a finite stack alphabet $\Gamma$, a bottom symbol $\gamma_\bot \notin \Gamma$ and $F \subseteq Q$, pushes a symbol of $\Gamma$ on each letter tagged $\mathit{call}$, pops one on each letter tagged $\mathit{ret}$ (leaving the stack unchanged when only $\gamma_\bot$ is left) and leaves the stack unchanged on each letter tagged $\mathit{int}$. Its runs on infinite words start from an initial state with stack $\gamma_\bot$. A run is accepting under the *Büchi* condition if it visits $F$ infinitely often, and under the *co-Büchi* condition if from some point on it never visits $F$. $P$ is *deterministic* if $|Q_0| = 1$, each state has at most one transition on each letter tagged $\mathit{call}$ or $\mathit{int}$, and at most one transition on each letter tagged $\mathit{ret}$ for each top stack symbol. A deterministic or nondeterministic $P$ accepts a word if some run on it is accepting, and a *universal* $P$ if every run on it is accepting. The *visibly pushdown modular game problem* is to decide, given $G$ and $P$, whether player 0 has a modular strategy under which $P$ accepts the word of every conforming play.

**Theorem.** The visibly pushdown modular game problem is [EXPTIME](../../../complexity-classes/time-and-space-complexity-classes/exp.md)-complete when $P$ is a deterministic visibly pushdown automaton with Büchi or with co-Büchi acceptance, and also when $P$ is a universal one with either acceptance condition. It is decidable in doubly exponential time when $P$ is a nondeterministic Büchi or a nondeterministic co-Büchi visibly pushdown automaton.

## Expansion

Pages needed: visibly pushdown automata on infinite words with co-Büchi acceptance and the deterministic and universal ones, beside the Büchi automata of [ω-visibly pushdown languages](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/omega-visibly-pushdown-languages.md); the EXPTIME lower bound, which the source takes from finite-state modular games (its reference [5], p. 261); the word of a play; the visibly pushdown modular game problem; modular games with finite-state winning conditions and their solution; the reduction; the universal and nondeterministic cases; and the tree-automaton construction of Section 6.

## Remarks

The source's claims beyond the statement above. With winning conditions given by CaRet or NWTL formulas the problem is complete for doubly exponential time (Theorem 5, p. 267), and it is already hard for doubly exponential time for conjunctions of disjunctions of path formulas of bounded size (Lemma 6, p. 268).

## Depends on

- [Modular games on recursive game graphs](modular-games-on-recursive-game-graphs.md)
- [Visibly pushdown automata and visibly pushdown languages](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/visibly-pushdown-automata.md)
- [ω-visibly pushdown languages are closed under complement but not determinizable](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/omega-visibly-pushdown-languages.md)
- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)

## Proof depends on

None.

## Sources

- I. De Crescenzo, S. La Torre and Y. Velner, *Visibly pushdown modular games*, in *GandALF 2014*, Electronic Proceedings in Theoretical Computer Science 161, pp. 260–274, 2014, doi:10.4204/EPTCS.161.22, read as arXiv:1408.5969v1, the proceedings version: visibly pushdown automata, their acceptance conditions and the visibly pushdown modular game problem (§4, pp. 265–266); the reduction and Theorems 2, 3 and 4 (§4, pp. 266–267); Theorem 5 and Lemma 6 (§5, pp. 267–268); the construction of Section 6 and Theorem 13 (pp. 269–273). <https://arxiv.org/abs/1408.5969v1>
