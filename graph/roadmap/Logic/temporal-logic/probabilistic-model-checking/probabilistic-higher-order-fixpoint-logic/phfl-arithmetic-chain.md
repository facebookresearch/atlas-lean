# Four-state Markov chain for the PHFL arithmetic encoding

Define $M_*$ to have four distinct states $s_0,s'_0,s_1,s'_1$, with initial state $s_0$. From $s_0$ the chain moves to $s_1$ or $s'_0$, each with probability $1/2$; from $s'_0$ it moves to $s_0$ or $s'_1$, each with probability $1/2$. From $s_1$ it moves to $s_0$ with probability $1$, and from $s'_1$ it moves to $s'_0$ with probability $1$. All other transition probabilities are zero. For $i\in\{0,1\}$, the distinct atomic labels $p_i$ and $p'_i$ hold exactly at $s_i$ and $s'_i$, respectively. These four labels are the vocabulary used by the arithmetic encoding.

## Depends on

- [Probabilistic higher-order fixpoint logic](probabilistic-higher-order-fixpoint-logic.md)

## Proof depends on

None.

## Sources

- Y. Mitani, N. Kobayashi and T. Tsukada, "A Probabilistic Higher-order Fixpoint Logic", Logical Methods in Computer Science 17(4), 2021, doi:10.46298/lmcs-17(4:15)2021, arXiv:2011.14303v4, Section 4.2, Figure 3 and the chain definition, p. 15:13.
