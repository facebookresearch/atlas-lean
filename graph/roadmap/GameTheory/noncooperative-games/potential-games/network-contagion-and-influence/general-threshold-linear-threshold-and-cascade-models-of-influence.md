# General threshold model

For a vertex set $V$, a general threshold model assigns each vertex $v\in V$ a real-valued
score $g_v$ on the finite subsets of $V$. For all finite $A\subseteq B\subseteq V$,
$g_v(A)\le g_v(B)$. Also $g_v(\emptyset)=0$, and $0\le g_v(A)\le 1$ for every finite
$A\subseteq V$. This is the score data alone: a graph, a seed set, and thresholds
are inputs to the associated diffusion process, not fields of the score model.

## Related topics

- [Linear threshold weights](linear-threshold-weights.md)
- [Linear weights as threshold scores](linear-threshold-score.md)
- [Final active set of a threshold process](threshold-final-active-set.md)
- [Cascade activation probabilities](cascade-activation-probabilities.md)
- [Order independence of cascade trials](cascade-order-independence.md)
- [Independent cascade model](independent-cascade-model.md)
- [Final state of a cascade process](cascade-final-state.md)
- [Independent uniform coordinates](uniform-coordinates.md)
- [Influence in a threshold process](threshold-influence.md)
- [Influence in a cascade process](cascade-influence.md)
- [Submodular set function](../../../../ComputerScience/approximation-algorithms/maximum-n-times-coverage/is-submodular.md)

## Sources

- David Kempe, Jon Kleinberg and Eva Tardos, "Maximizing the Spread of Influence through a Social Network", Proceedings of the Ninth ACM SIGKDD International Conference on Knowledge Discovery and Data Mining, 2003.
- David Kempe, Jon Kleinberg and Eva Tardos, "Influential Nodes in a Diffusion Model for Social Networks", Automata, Languages and Programming (ICALP 2005), 2005, §3 (activation functions and Eq. (1) at the empty set), <https://www.cs.cornell.edu/home/kleinber/icalp05-inf.pdf>.
- Jon Kleinberg, "Cascading Behavior in Networks: Algorithmic and Economic Issues", Algorithmic Game Theory, Cambridge University Press, 2007.
