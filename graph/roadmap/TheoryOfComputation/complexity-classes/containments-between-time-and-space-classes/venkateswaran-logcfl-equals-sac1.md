# Venkateswaran's theorem: LOGCFL equals SAC¹

Venkateswaran characterized LOGCFL, the closure of the context-free languages under logspace reductions, as the class of languages decided by logarithmic-depth semi-unbounded fan-in circuits.

**Theorem (Venkateswaran, 1991).** Let $\mathrm{LOGCFL}$ be the class of languages logspace many-one reducible to a context-free language, and let $\mathrm{SAC}^1$ be the class of languages decided by logspace-uniform families of Boolean circuits of polynomial size and depth $O(\log n)$ whose $\wedge$ gates have fan-in at most $2$, whose $\vee$ gates have unbounded fan-in, and whose negations occur only at the inputs. Then $\mathrm{LOGCFL} = \mathrm{SAC}^1$.

## Expansion

Sudborough showed that LOGCFL equals the class of languages accepted by logspace nondeterministic auxiliary pushdown automata in polynomial time. Venkateswaran converts such machines into semi-unbounded circuits by a divide-and-conquer on surface configurations, and conversely evaluates a semi-unbounded circuit of logarithmic depth by an auxiliary pushdown automaton that traverses a proof tree of polynomial size, using the pushdown to store the path.

Key unstated prerequisites needed before this node is ready for formalization:

- Sudborough's characterization of LOGCFL by polynomial-time logspace auxiliary pushdown automata.
- Proof trees of monotone circuits and their size bound for semi-unbounded circuits.

## Depends on

- [The class NC](../time-and-space-complexity-classes/nc.md)

## Proof depends on

- [The class NC](../time-and-space-complexity-classes/nc.md)

## Sources

- H. Venkateswaran, "Properties that characterize LOGCFL", Journal of Computer and System Sciences 43(2) (1991), 380–404, [doi:10.1016/0022-0000(91)90020-6](https://doi.org/10.1016/0022-0000%2891%2990020-6) (main theorem, stated in the abstract and Section 1).
