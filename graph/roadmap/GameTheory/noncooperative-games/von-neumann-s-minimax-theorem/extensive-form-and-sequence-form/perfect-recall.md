# Perfect recall

Fix a player $i$ in an extensive-form game tree with decidable equality of players.
At a node $u$, the [sequence](../perfect-recall-on-decision-occurrences/own-past.md)
$\sigma_i(u)$ lists, in order from the root, the pairs $(h,a)$ where $i$ chose action $a$
at information set $h$ strictly before reaching $u$. It omits chance moves and other
players' choices. At a terminal node this list is the player's *trace*.

Player $i$ has **perfect recall** if, whenever the same information set $h$ of $i$
appears at two positions in terminal traces, the prefixes strictly before those positions
are equal. The traces may belong to the same terminal history, and the actions taken at
$h$ need not agree. All root-to-terminal paths count, even those of probability zero.
An information set absent from all traces imposes no condition.

When every player's action set at each information set is nonempty, this is
[equivalent](../perfect-recall-on-decision-occurrences/perfect-recall-iff-own-past-eq.md)
to requiring $\sigma_i(u)=\sigma_i(v)$ for any two decision nodes $u,v$ in the same
information set of $i$. Thus each information set $h$ of $i$ that occurs in the tree
has a unique preceding sequence $\sigma_h$ under perfect recall.

## Sources

- Bernhard von Stengel, *Equilibrium Computation for Two-Player Games in Strategic and Extensive Form*, in *Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 3 (not read; unverified).
