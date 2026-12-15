# A valid tiling makes the powers of the error state pairwise distinct

Let $T$ be a finite [NW-deterministic](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) [Wang tile set](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md), and let $t:\mathbb Z^2\to T$ be a [valid Wang tiling](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md). Let $\mathcal A_T=(A,\Sigma,\delta,\sigma)$ be the [Mealy automaton of $T$](mealy-automaton-of-a-tile-set.md), and let $\sigma_\bot$ be the map induced by its state $\bot$. For each integer $n\geq 0$, define the infinite word

$$
w_n=(t(k+n,k))_{k\geq 0}.
$$

For all integers $n,m\geq 0$,

$$
\sigma_\bot^m(w_n)=\bot^m w_{m+n},
$$

where $\sigma_\bot^m$ is the $m$-fold iterate and $\bot^m$ is a prefix of $m$ copies of $\bot$. The maps $\sigma_\bot^m$ are pairwise distinct.

## Depends on

- [Wang tiles and valid tilings](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Mealy automaton of a tile set](mealy-automaton-of-a-tile-set.md)

## Proof depends on

None.

## Sources

- P. Gillibert, "The finiteness problem for automaton semigroups is undecidable", *International Journal of Algebra and Computation* 24 (2014), no. 1, 1–9, doi:10.1142/S0218196714500015; read as arXiv:1304.2295v2, <https://arxiv.org/abs/1304.2295v2>: Lemma 3.11 with its proof, Remark 3.10, equation (3.1), and §2.
