# Core verification in stochastic lossy channel games is undecidable

For concurrent stochastic games over a lossy channel whose players have almost-sure LTL objectives, no algorithm decides whether some, or every, strategy profile in the core satisfies a given almost-sure LTL property.

**Lossy channel arenas.** A channel holds a word $\mu \in M^*$ over a finite message alphabet $M$; after each round every message is lost independently with a fixed rational probability $\lambda \in (0, 1)$. A *channel operation* leaves the word unchanged ($\mathit{nop}$), sends $m$ ($!m$, taking $\mu$ to $m\mu$) or receives $m$ ($?m$, taking $wm$ to $w$ and undefined on other words).

An $n$-player *concurrent stochastic lossy channel arena* has players $1,\ldots,n$ with $n \ge 1$, a finite set $L$ of locations with initial location $l_0$, and pairwise disjoint finite action sets $\mathit{Act}_i$. A table $\mathit{Tab}$ assigns to each location and action profile a rational probability distribution on pairs of a next location and a channel operation. A state is a word $l\mu$ with $l \in L$ and $\mu \in M^*$; initially the location is $l_0$ and the channel is empty.

An action is allowed at $l\mu$ if, for every choice of the other players' actions, each operation to which the table gives positive probability is defined on $\mu$. We consider inputs with at least one allowed action per player at every state. A strategy assigns a distribution on allowed actions to each nonempty finite history of states, without a memory bound. The players sample their actions simultaneously and independently. The table then selects a location and an operation, and the operation takes effect before message loss. These rules give each strategy profile a probability measure on infinite state sequences.

**Objectives and the core.** Atomic propositions are regular sets of state words, given by finite automata. An LTL formula $\varphi$ is evaluated from the start of the state sequence. The *almost-sure* property $\mathsf{AS}(\varphi)$ holds for a profile when the paths satisfying $\varphi$ have probability $1$. A *game* adds an objective $\Phi_i$ for each player $i$; player $i$ *wins* under a profile if $\Phi_i$ holds. A joint strategy of a nonempty coalition $C$ is a *beneficial deviation* from a profile $\vec\sigma$ if all members of $C$ lose under $\vec\sigma$ and all win whatever the other players do. The *core* is the set of profiles that admit no beneficial deviation. Given a game and a property $\Gamma$, *E-Core* asks whether some profile in the core satisfies $\Gamma$, and *A-Core* asks whether every profile in the core does.

**Proposition (Stan, Najib, Lin and Abdulla).** When the objectives of the players and the property $\Gamma$ are almost-sure LTL properties, E-Core and A-Core are undecidable (Proposition 17). This already holds for the fragment built from regular predicates using conjunction, disjunction, next, eventually and always (Section 2, Definition 3).

## Remarks

The source's claims beyond the statement above.

The same paper shows that both problems become decidable when the objectives are almost-sure reachability or safety and $\Gamma = \mathsf{AS}(\varphi)$ for a homogeneous conjunction $\varphi$, of the form $\bigwedge_i \Diamond R_i$, $\bigwedge_i \Box R_i$ or $\bigwedge_i \Box\Diamond R_i$ with regular sets of states $R_i$ (Theorem 32).

## Depends on

- [Regular languages](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on runs](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies-2.md)
- [Markov chain path measure](../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-path-measure.md) (on finite histories)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Almost-sure recurrence with persistence on one lossy channel is undecidable](almost-sure-recurrence-and-persistence.md)
- [Always eventually means infinitely often](../../../../Logic/temporal-logic/linear-temporal-logic/always-eventually-iff.md)
- [Eventually always means from some point on](../../../../Logic/temporal-logic/linear-temporal-logic/eventually-always-iff.md)
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Sources

- D. Stan, M. Najib, A. W. Lin and P. A. Abdulla, "Concurrent Stochastic Lossy Channel Games", in *32nd EACSL Annual Conference on Computer Science Logic (CSL 2024)*, Leibniz International Proceedings in Informatics (LIPIcs) 288, 2024, paper 46, doi:10.4230/LIPIcs.CSL.2024.46; read as arXiv:2311.17037v1, <https://arxiv.org/abs/2311.17037v1>: Proposition 17 in Section 4 (undecidability of E-Core and A-Core for almost-sure LTL objectives) with the argument before it, the definitions of channel operations, arenas, strategies, objectives, beneficial deviations and the core in Sections 3 and 4, and Theorem 32 (the decidability theorem of Section 7), in the numbering of that version.
