# Language containment for one-counter nets is undecidable

Given two one-counter nets $\mathcal A$ and $\mathcal B$ over the same finite alphabet, it is undecidable whether $L(\mathcal A)\subseteq L(\mathcal B)$. Here the language consists of finite words accepted from counter value zero by reaching an accepting state.

## Depends on

- [Counter nets](counter-nets.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Trace inclusion and trace equivalence of one-counter nets are undecidable](../trace-equivalence-of-one-counter-nets/trace-inclusion-of-one-counter-nets-is-undecidable.md) (the trace-inclusion construction starts both counters at zero; for traces every state accepts).

## Sources

- S. Almagor, G. Avni, H. Sinclair-Banks and A. Yeshurun, [*Dimension-Minimality and Primality of Counter Nets*](https://doi.org/10.1007/978-3-031-57231-9_11), FoSSaCS 2024, §2, p. 232 (acceptance), and §5, p. 242 (the language-containment problem).
- P. Hofman, R. Mayr and P. Totzke, [*Decidability of Weak Simulation on One-Counter Nets*](https://doi.org/10.1109/LICS.2013.26), LICS 2013; [full version](https://arxiv.org/abs/1304.4104v2), §7, Theorem 20 and its proof (trace inclusion from initial counter values zero).
