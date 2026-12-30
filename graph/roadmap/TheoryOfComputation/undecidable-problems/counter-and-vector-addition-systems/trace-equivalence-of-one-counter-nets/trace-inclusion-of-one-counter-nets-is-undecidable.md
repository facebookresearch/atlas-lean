# Trace inclusion and trace equivalence of one-counter nets are undecidable

Let $M$ and $N$ be one-counter nets over the same finite action alphabet, given by finite transition tables. An instance also specifies a control state $p$ of $M$, a control state $q$ of $N$, and initial counter values $m,n\in\mathbb{N}$. Write $T_M(p,m)$ and $T_N(q,n)$ for the sets of finite words labeling paths from the respective configurations, with no requirement on where a path ends.

**Theorem (Hofman, Mayr and Totzke).** Neither trace inclusion, $T_M(p,m)\subseteq T_N(q,n)$, nor trace equivalence, $T_M(p,m)=T_N(q,n)$, is decidable. That is, for each predicate there is no algorithm that terminates and answers correctly on every such instance. Both problems are undecidable even when $m=n=0$.

## Proof

The reward-accumulator reduction maps weighted-automaton containment to trace inclusion between zero-counter configurations. Since weighted-automaton containment is undecidable, so is this restricted trace-inclusion problem.

To reduce zero-counter trace inclusion to trace equivalence, take disjoint copies of the two nets and add a fresh control state $s$. For every transition out of either original starting control state, add a transition out of $s$ with the same action, update, and destination in the corresponding copy. No transition enters $s$. With the counter initially zero, the first step has exactly the same enabling condition as the corresponding original step. Every nonempty path from $(s,0)$ therefore takes its first step into one copy and stays there. The empty trace is present at all starts, so the trace set from $(s,0)$ is exactly $T_M(p,0)\cup T_N(q,0)$. It equals the trace set from $(q,0)$ in the second copy exactly when $T_M(p,0)\subseteq T_N(q,0)$.

## Depends on

- [Traces of one-counter net processes](one-counter-net-process-traces.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Containment of weighted finite automata is undecidable](weighted-automaton-containment-is-undecidable.md)
- [Weighted-automaton containment reduces to one-counter net trace inclusion](weighted-containment-to-counter-net-trace-inclusion.md)

## Remarks

The theorem number refers to the 2014 extended arXiv preprint of the LICS paper. The restriction to zero initial counters follows from the construction in its proof.

## Sources

- P. Hofman, R. Mayr and P. Totzke, *Decidability of Weak Simulation on One-counter Nets*, LICS 2013, pp. 203–212, https://doi.org/10.1109/LICS.2013.26; [extended version (2014)](https://arxiv.org/html/1304.4104v2), §7, Theorem 20 and its proof.
