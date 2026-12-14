# Cellular automata on $\mathbb{Z}^d$

For any nonnegative integer $d$, a $d$-dimensional *cellular automaton* is a triple $(S, N, f)$ of a finite state set $S$ (not required to be nonempty), a *neighborhood vector*
$N = (\vec{x}_1, \dots, \vec{x}_n)$ of $n$ distinct elements of $\mathbb{Z}^d$, where $n$ is a nonnegative integer, and a *local rule* $f : S^n \to S$. Here $\mathbb{Z}^0$ and $S^0$ each consist of one empty tuple.
Algorithms receive $S$, $N$ and $f$. A [configuration](configuration.md) is a map $c : \mathbb{Z}^d \to S$; the automaton acts on
configurations by its [global transition function](global-trans.md), and it is *injective*, *surjective* or *bijective* when that function
is. Two triples can have the same global transition function, for instance when an extra distinct offset is available and the new local rule ignores it.

## Related topics

- [Reversibility](is-reversible.md): a cellular automaton with the same dimension and states has the inverse global transition function.
- [Nilpotency](is-nilpotent.md): some positive iterate sends all configurations to one common configuration.
- [Coordinate shift](shift.md): the offset vector consists of one coordinate unit vector and the local rule returns the state at that offset.
- [Topology of cellular automata](cellular-automaton-topology-wanted.md): the configuration space in the product topology is compact, and each global transition function is continuous and commutes with coordinate shifts.

## Sources

- J. Kari, "Theory of cellular automata: a survey", *Theoretical Computer Science* 334(1–3):3–33, 2005: Sections 2.1 (definition), 2.3 (shifts), 2.4 (nilpotency and reversibility), 2.7 (topology) and 3 (injective, surjective and bijective automata).
