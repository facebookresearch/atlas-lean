# The two-counter net for partitioning blocks

Let $\mathcal P$ be the two-counter net of Almagor, Avni, Sinclair-Banks and Yeshurun over $\{a,b,c,\#\}$. It has two initial states, one for each counter. In initial state $i$, reading $a$ increments counter $i$. Reading $\#$ in either initial state can take the net to either initial state or to the first accepting state, without changing the counters.

The first accepting state has a $b$-loop that decrements the first counter and a $c$-transition to the second accepting state that decrements the second counter. The second accepting state has a $c$-loop that decrements the second counter. These are all the transitions; a counter not mentioned in an update is unchanged. Both counters start at zero, and a transition cannot make either negative.

Thus each block of $a$'s ending in $\#$ is counted entirely towards the subsequent $b$'s or entirely towards the subsequent $c$'s. For example, $a^{10}\#a^{20}\#a^{15}\#b^{15}c^{30}$ is accepted: the last block supplies the $b$'s and the first two supply the $c$'s.

## Depends on

- [Counter nets](counter-nets.md)

## Proof depends on

This is a definition.

## Sources

- S. Almagor, G. Avni, H. Sinclair-Banks and A. Yeshurun, [*Dimension-Minimality and Primality of Counter Nets*](https://doi.org/10.1007/978-3-031-57231-9_11), FoSSaCS 2024, §4, Example 2 and Figure 2, p. 234.
