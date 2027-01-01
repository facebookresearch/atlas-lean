# Closed feasibility sets for finite global probability windows

Let $M$ be a finite Markov decision process with rational transition probabilities, labeled states and initial state $s_0$. Each state has at least one enabled action. A history $h=s_0a_0s_1\cdots a_{r-1}s_r$ has length $r$, with enabled actions and positive transition probabilities to the indicated successors. A randomized strategy assigns a real probability distribution on enabled actions to each history. Give the strategy space the product topology of these finite-dimensional probability simplices, with separate coordinates even for histories ending in the same state.

In the induced Markov chain the state $h$ carries the labels of its last state $s$. Its transition to the extended history $h\,a\,s'$ has probability $\sigma(h)(a)P(s,a,s')$, where $\sigma$ is the strategy and $P$ is the transition law of $M$.

A *flat window formula* is built by conjunction and disjunction from literals $p,\neg p$ and comparisons

$$
\sum_{i=1}^k c_i\Pr(\varphi_i)\succcurlyeq c_0,\qquad
c_0,\ldots,c_k\in\mathbb Z,\qquad \succcurlyeq\ \in\{\ge,>\}.
$$

The probability starts at the current history in the induced chain. Each $\varphi_i$ has a horizon $\ell\in\mathbb N$ and one of these forms, with $\Psi,\Psi_1,\Psi_2$ Boolean combinations of state literals:

- $\mathbf X^\ell\Psi$: $\Psi$ holds at step $\ell$, counting the current position as step zero.
- $\Psi_1\mathbf U^\ell\Psi_2$: for some $0\le j\le\ell$, $\Psi_2$ holds at $j$ and $\Psi_1$ holds at all earlier positions.
- $\Psi_1\mathbf W^\ell\Psi_2$: the until condition holds or $\Psi_1$ holds from step zero through step $\ell$ inclusive.

The formula is *non-strict* when all its comparisons use $\ge$. Let $\Phi$ be flat and non-strict. A strategy is correct at $h$ if the probability of the prefix $h$ from $s_0$ is zero or $\Phi$ holds at $h$. Thus correctness at all histories means satisfaction of $\forall\mathbf G\,\Phi$ at $s_0$: every reachable history satisfies $\Phi$.

For each $h$ the set of strategies correct at $h$ is closed. Consequently there exists one strategy correct at every history if and only if, for each integer $N\ge0$, there exists a strategy correct at every history of length at most $N$. The strategy in the finite test may depend on $N$.

## Depends on

- [Markov decision processes and adversaries](../markov-decision-processes-and-adversaries.md)
- [Discrete-time Markov chains](../discrete-time-markov-chains.md)
- [PCTL](../pctl.md): the window probabilities here are evaluated in the chain of the chosen strategy.
- [Product topology](../../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Closed set](../../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Proof depends on

- [History-dependent randomized policies and trajectory laws](../../../../../ComputerScience/heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md)
- [Tychonoff's theorem](../../../../../Topology/compactness/tychonoff-theorem.md)
- [A map between topological spaces is continuous if and only if preimages of closed sets are closed](../../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md)
- [A finite union of closed sets is closed](../../../../../Topology/topological-spaces/open-and-closed-sets/closed-sets-finite-union-closed.md)
- [An arbitrary intersection of closed sets is closed](../../../../../Topology/topological-spaces/open-and-closed-sets/closed-intersection-of-an-indexed-family.md)
- [Compactness by finite subcovers](../../../../../Topology/compactness/compact-subsets/finite-subcover.md)

## Expansion

- Express each window probability using only continuation weights, including at a prefix of probability zero. Compare closedness for non-strict and strict comparisons.

## Sources

- B. Bordais, D. Busatto-Gaston, S. Guha and J.-F. Raskin, *Strategy Synthesis for Global Window PCTL*, in *49th International Colloquium on Automata, Languages, and Programming (ICALP 2022)*, Leibniz International Proceedings in Informatics 229, Schloss Dagstuhl, 2022, pp. 115:1–115:20, doi:[10.4230/LIPIcs.ICALP.2022.115](https://doi.org/10.4230/LIPIcs.ICALP.2022.115); in the numbering of arXiv:2204.14107v1, Theorem 24 and Section 3 (not read; unverified), for the global-window conventions and membership context.
- The closedness and compactness result is derived here.
