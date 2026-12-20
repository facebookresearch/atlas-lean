# Restricted labelled affine VASS

A restricted LAVASS is an LAVASS whose counters come in pairs, in which the first counter of each pair is left unchanged or incremented, and is incremented at every transition from its first increment on, the second counter is only doubled or doubled plus one, and a configuration is accepting when the two counters of every pair are equal.

Write $\mathrm{id}$ for the map $x \mapsto x$, $\mathrm{++}$ for $x \mapsto x + 1$, and $\times 2$ and $\times 2{+}1$ for $x \mapsto 2x$ and $x \mapsto 2x + 1$. An [LAVASS](labelled-affine-vector-addition-systems-with-states.md) is *restricted* if it has an even number $2d$ of counters, called $x_i, y_i$ for $1 \le i \le d$, such that every pair $(x_i, y_i)$, with $x_i$ the first counter (its *$x$-counter*) and $y_i$ the second (its *$y$-counter*), satisfies:

1. every update of the first counter is $\mathrm{id}$ or $\mathrm{++}$;
2. every update of the second counter is $\times 2$ or $\times 2{+}1$;
3. once the first counter has been incremented on a run, it is incremented at every subsequent transition of that run;
4. only configurations in which the value of the first counter equals the value of the second counter are accepted,

and the set of final counter values is defined by $\Phi \equiv \bigwedge_{1 \le i \le d} x_i = y_i$.

*Where this differs from the usual definitions.* The restriction is the source's own; it is not a standard notion of affine VASS.

## Depends on

- [Labelled affine vector addition systems with states](labelled-affine-vector-addition-systems-with-states.md)

## Proof depends on

None.

## Sources

- A. Draghici, C. Haase and F. Manea, "Semënov arithmetic, affine VASS, and string constraints", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 29, 2024, doi:[10.4230/LIPIcs.STACS.2024.29](https://doi.org/10.4230/LIPIcs.STACS.2024.29), numbering of this published version: Section 3, Properties (i)–(iv) after Figure 1 and Definition 5, and the conventions on id, $\mathrm{++}$, $\times 2$ and $\times 2{+}1$ before Figure 1.
