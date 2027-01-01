# Mealy automaton of a tile set

Let $T$ be a finite [NW-deterministic](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) set of [Wang tiles](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md), and let $\bot$ be a symbol not in $T$. The [Mealy automaton](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/sequential-transducers-mealy-and-moore-machines/mealy-machine.md) of $T$ is $\mathcal A_T=(A,\Sigma,\delta,\sigma)$, where $A=\Sigma=T\sqcup\{\bot\}$ and

$$
\delta(x,y)=y \qquad (x\in A,\ y\in\Sigma).
$$

Its output map is

$$
\sigma(x,y)=
\begin{cases}
r,&x=s\in T,\ y=t\in T,\ r\in T,\ r_N=t_S,\ r_W=s_E,\\
\bot,&\text{otherwise}.
\end{cases}
$$

So $\mathcal A_T$ is a reset automaton: the new state is the letter just read and does not depend on the old one. For tiles $s$ and $t$ the output $\sigma(s,t)$ is the tile whose north color is the south color of $t$ and whose west color is the east color of $s$, if $T$ has such a tile; there is at most one, since $T$ is NW-deterministic.

## Depends on

- [Wang tiles and valid tilings](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Mealy machine](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/sequential-transducers-mealy-and-moore-machines/mealy-machine.md)

## Proof depends on

None.

## Sources

- P. Gillibert, "The finiteness problem for automaton semigroups is undecidable", *International Journal of Algebra and Computation* 24 (2014), no. 1, 1–9, doi:10.1142/S0218196714500015; read as arXiv:1304.2295v2, <https://arxiv.org/abs/1304.2295v2>: Definition 3.8.
