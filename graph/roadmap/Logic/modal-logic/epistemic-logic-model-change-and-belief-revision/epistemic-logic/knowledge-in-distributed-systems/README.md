# Knowledge in distributed systems

Halpern and Moses model a distributed system as a finite set of processors that communicate by sending messages, and say what a processor knows at each point of a run. The journal version of their paper gives a formal model: a system is a set of runs, a point is a run together with a time, and a processor knows a fact at a point when the fact holds at every point at which the processor has the same view. The conference version describes knowledge through deduction and defines when a system has attained common knowledge.

- [Systems of runs](systems-of-runs.md)
- [View-based knowledge interpretations](view-based-knowledge-interpretations.md)
- [Complete-history interpretation](complete-history-interpretation.md)
- [S5 properties of knowledge in view-based interpretations](s5-properties-of-view-based-knowledge.md)
- [Supporting and attaining common knowledge](supporting-and-attaining-common-knowledge.md)
- [Under knowledge consistency, a processor supports common knowledge exactly when the system has attained it](support-of-common-knowledge-is-attainment.md)

In a view-based interpretation, the points of the system are the worlds of a multi-agent Kripke model in which a processor relates two points when it has the same view at both, and $K_i$, $E_G$ and $C_G$ are evaluated in that model. [Common knowledge as a greatest fixed point](../common-knowledge-as-a-greatest-fixed-point.md) states the corresponding operators on sets of worlds for an arbitrary Kripke model.

In the conference version, a processor is a state machine with a clock, whose state at a given time is determined by its initial state, its clock time and its message history, the sequence of messages it has sent and received with the times on its clock at which it sent or received them. A processor knows a formula $p$, written $K_i p$, exactly when it can deduce $p$ from its initial information and the information it acquires through messages, using rules that are sound and monotone in the information and in time. Processors do not forget, and they are honest: a processor sends a message stating $p$ only if it knows $p$. The system is then always knowledge consistent, and every fact that can be known is stable: once true, it remains true. A protocol is a possibly nondeterministic distributed algorithm, and a run is a particular execution of it.

## Sources

J. Y. Halpern and Y. Moses, "Knowledge and common knowledge in a distributed environment", in *Proceedings of the Third Annual ACM Symposium on Principles of Distributed Computing (PODC '84)*, 1984, pp. 50–61, doi:[10.1145/800222.806735](https://doi.org/10.1145/800222.806735), [open copy](https://groups.csail.mit.edu/tds/papers/Halpern/podc84.pdf): p. 51 (group knowledge and common knowledge) and p. 54 (processors with clocks and message histories, knowledge through sound deduction, no forgetting and honesty, knowledge consistency, stable facts, protocols and runs, supporting and attaining common knowledge, and Lemma 1).

J. Y. Halpern and Y. Moses, "Knowledge and common knowledge in a distributed environment", *Journal of the ACM* 37(3):549–587, 1990, doi:[10.1145/79147.79161](https://doi.org/10.1145/79147.79161), read as [arXiv:cs/0006009v1](https://arxiv.org/abs/cs/0006009v1), whose page numbers are used: Section 5, pp. 10–11 (systems of runs), Section 6, pp. 12–16 (view-based knowledge interpretations, Proposition 1 and the complete-history interpretation), and Section 11, p. 28 (stable facts).

R. Fagin, J. Y. Halpern, Y. Moses and M. Y. Vardi, *Reasoning About Knowledge*, MIT Press, 1995 (not opened).
