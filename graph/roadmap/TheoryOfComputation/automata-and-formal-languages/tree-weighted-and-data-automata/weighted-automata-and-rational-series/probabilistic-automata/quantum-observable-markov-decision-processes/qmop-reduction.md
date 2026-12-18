# An impossible outcome sequence characterizes certain goal reachability

Let $K_1,\ldots,K_m$ be the Kraus matrices of a measurement on $\mathbb C^d$, with $m,d\ge 1$
and $\sum_i K_i^\dagger K_i=I_d$. Form the goal QOMDP $Q(K)$ with one action per outcome,
initial state $I_{d+1}/(d+1)$ and goal the projector onto the extra coordinate.

**Reduction.** The following are equivalent:

- Some stationary policy in $Q(K)$ reaches the goal with probability one by a common finite deadline.
- There is a word $i_1,\ldots,i_n$ over $\{1,\ldots,m\}$, with $n\ge 1$, such that
  $P^\dagger P=0$ for $P=K_{i_n}\cdots K_{i_1}$.

The second condition says that $P=0$: the word cannot occur when the measurement is repeated
on its own output, even from a full-rank density matrix. For rational $K_i$ this is precisely
the yes condition of the quantum measurement occurrence problem (QMOP). In exact input
representations allowing the construction of $Q(K)$ to be carried out effectively, the map
$K\mapsto Q(K)$ is thus a many-one reduction from QMOP to finite-time goal reachability.

## Depends on

- [Goal QOMDPs and finite-time reachability](goal-qomdps.md)
- [Turning measurement outcomes into actions of a goal QOMDP](measurement-actions.md)
- [Quantum measurement occurrence is undecidable for nine outcomes in dimension 15](../../../../../../QuantumInformation/quantum-foundations/quantum-measurement-occurrence/quantum-measurement-occurrence-is-undecidable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Probability of missing the goal along a policy path](policy-path-probability.md)

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, *Quantum POMDPs*, Physical Review A **90**, 032311 (2014), [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2), §IV.A, Definitions 4–5 and the two directions in the proof of Theorem 10, pp. 5–6 and 10.
- J. Eisert, M. P. Müller and C. Gogolin, *Quantum measurement occurrence is undecidable*, Physical Review Letters **108**, 260501 (2012), [arXiv:1111.3965v3](https://arxiv.org/abs/1111.3965v3), p. 2, definition of QMOP and the zero-product criterion following equation (2).
