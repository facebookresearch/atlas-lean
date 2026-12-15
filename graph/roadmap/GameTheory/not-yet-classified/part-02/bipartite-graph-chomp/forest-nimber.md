# For a forest the component count supplies the edge parity bit

With $v$ vertices and
$c$ connected components, the heap size is $(v\bmod2)+2((v+c)\bmod2)$. This includes the empty
forest and singleton components.

## Sources

- Khandhawit and Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), v1, January 14, 2011, §4, Corollary 1 (forest specialization).
