# Counter overflows reduce to violations of a given MTL variability bound

For a counter machine and a bound one can construct an MTL formula over dense time that has a model whose variability exceeds the bound exactly when the first counter exceeds the bound in some computation.

**Lemma (Furia and Spoletini).** For every $n$-counter machine $M$ with $n\ge 3$ (as on [the bounded counter problem](bounded-counter-problem-is-sigma-0-1-complete.md)) and every $\beta \in \mathbb N$ one can effectively construct a [metric temporal logic](metric-temporal-logic.md) formula $\psi_{M,\beta}$, interpreted over timed words on $\mathbb R_{\ge 0}$ with the continuous semantics, such that $v_0$ exceeds $\beta$ in some computation of $M$ if and only if $\psi_{M,\beta}$ has a model whose variability is not bounded by $\beta/1$.

## Depends on

- [Metric temporal logic](metric-temporal-logic.md)
- [The bounded counter problem for nondeterministic counter machines is Σ⁰₁-complete](bounded-counter-problem-is-sigma-0-1-complete.md)

## Proof depends on

None.

## Proof sketch

Use the counter encoding of the source, with a block $[2nt,2nt+2n)$ per configuration. A location marker is at $2nt$, and counter $v_i$ has exactly its stored number of $z_i$ events in the slot $(2nt+2i+1,2nt+2i+2)$. The encoding enforces the start state and zero counters, then uses time shifts by $2n$ to copy unchanged slots. At an increment or decrement the corresponding slot gains or loses exactly one event; a branch tests emptiness of its slot and changes the location marker. The source repeats the final configuration after halting. For a reachability test one can also let the encoding stop at any configuration and repeat it forever in a separate frozen mode. Before freezing, every step is a machine step; every finite computation prefix can then be extended to an infinite timed word, including prefixes ending at a blocked decrement.

Conjoin an eventual test at a location marker for at least $\beta+1$ distinct $z_0$ events in its slot. The first diamond has interval $(1,2)$ measured from the marker, and the subsequent $\beta$ diamonds use $(0,1)$ measured from the preceding $z_0$. Each chain stays within the same slot because the next $z_0$ slot is more than one time unit away. This corrects the source’s first offset for the displayed slot placement. The test makes satisfiability imply a real overflow, and any overflow gives a satisfying timed word. In every satisfying word the witnessed slot already violates the $\beta/1$ bound. No claim about the contribution of other slots or markers to overall variability is needed.

## Sources

- C. A. Furia and P. Spoletini, “Bounded Variability of Metric Temporal Logic”, [authors’ technical report](https://bugcounting.net/pubs/BoundedVarMTL-TR13.pdf), §4.2 and the proof of Lemma 8, which prints a two-counter version.
- C. A. Furia and P. Spoletini, “Bounded variability of metric temporal logic”, *Annals of Mathematics and Artificial Intelligence* 80 (2017), pp. 283–316, [doi:10.1007/s10472-016-9532-8](https://doi.org/10.1007/s10472-016-9532-8), §5.2 and Lemma 23 for the $n$-counter spacing and the overflow test; the offset and finite-prefix convention are made explicit above.
