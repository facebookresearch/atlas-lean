# MSO zero tests under arbitrary shortest-path markings

Let $T=\{1,2,3\}^2\times\{2\}$. For a stack $s\bot$ with $s\in T^*$, let $k_j(s)$ be the sum of
the $j$-th coordinates of its triples, for $j=1,2,3$. The empty word gives three zero sums.
Call $s$ even if all three sums are even. On even stacks the two integer counters are

$$
\left(\frac{k_1(s)-k_3(s)}{2},\frac{k_2(s)-k_3(s)}{2}\right).
$$

There exists a [deterministic real-time pushdown automaton](pushdown-configuration-graphs.md)
$\mathcal P$ with stack alphabet $T\cup\{\bot\}$, initial state $q$ and distinct input letters
$a_t$ for $t\in T$ with both of the following properties:

- In state $q$ each $a_t$ pushes $t$ and stays in $q$: $\delta(q,\gamma,a_t)=(q,t\gamma)$ for every
  stack symbol $\gamma$.
- For every [well-formed marking](well-formed-shortest-path-markings.md) $H$ of $G_{\mathcal P}$ and
  each $i\in\{1,2\}$ there is an [MSO formula](mso-theory-of-edge-labelled-graphs.md) $Z_i(x)$ whose
  sole free variable is the vertex variable $x$. For every vertex $v$, $H\models Z_i(v)$ if and only if
  $v=(q,s\bot)$ for an even $s$ with $k_i(s)=k_3(s)$.

## Depends on

- [Configuration graphs of deterministic real-time pushdown automata](pushdown-configuration-graphs.md)
- [Well-formed shortest-path markings](well-formed-shortest-path-markings.md)
- [Monadic second-order theory of an edge-labelled graph](mso-theory-of-edge-labelled-graphs.md)

## Proof depends on

None.

## Sources

- A. Carayol and O. Serre, [*Marking Shortest Paths On Pushdown Graphs Does Not Preserve MSO Decidability*](https://arxiv.org/pdf/1510.04000v2), *Information Processing Letters* 116(10), 638–643 (2016), arXiv:1510.04000v2, §3, proofs of Theorems 2 and 3, pp. 7–9 (triple stack, timed pops, even configurations and the two zero tests).
