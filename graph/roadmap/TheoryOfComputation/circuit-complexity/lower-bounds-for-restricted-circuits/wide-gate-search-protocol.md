# Search protocol for wide monotone gates

Consider a Boolean circuit of $d$ layers, with a designated output gate and an arbitrary
set of gate names. At every noninput layer each gate is an AND or OR of $k>0$ children;
the child indices are $0,\ldots,k-1$ and are encoded by $b$ bits, where $k\le2^b$.
Every input gate reads an unnegated variable, from an arbitrary variable set. One player
holds an assignment giving output zero and the other holds one giving output one. Starting
at the output, the players can follow one child per layer: at AND the first player sends
the child index, and at OR the second does. The final variable is zero on the first input
and one on the second. Each message is a function only of public information and the sending
player's input. In particular the $d$ messages use $db$ bits, also when subcircuits are shared.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
