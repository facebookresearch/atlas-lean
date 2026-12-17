# The rectangle tiling problem

A *tile type* $T$ is a [Wang tile](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) with colours $\mathit{up}(T)$, $\mathit{down}(T)$, $\mathit{left}(T)$ and $\mathit{right}(T)$ on its north, south, west and east edges. An instance of the *rectangle tiling problem* consists of a finite set $\mathfrak{T}$ of tile types, a tile type $I \in \mathfrak{T}$ and two colours $W$ (for wall) and $C$ (for ceiling). The instance *admits tiling* if there are integers $N, M \geq 1$ and a map $\tau : \{1, \dots, N\} \times \{1, \dots, M\} \to \mathfrak{T}$, giving the tile type that covers each position $(i, j)$ of the $N \times M$ grid, such that

- $\mathit{right}(\tau(i, j)) = \mathit{left}(\tau(i + 1, j))$ for $1 \le i < N$ and $1 \le j \le M$;
- $\mathit{up}(\tau(i, j)) = \mathit{down}(\tau(i, j + 1))$ for $1 \le i \le N$ and $1 \le j < M$;
- $\tau(1, 1) = I$;
- $\mathit{right}(\tau(N, j)) = W$ for $1 \le j \le M$; and
- $\mathit{up}(\tau(i, M)) = C$ for $1 \le i \le N$.

The rectangle tiling problem asks, given an instance, whether it admits tiling.

The first condition matches horizontally adjacent tiles as the source's construction does (axioms (2), (6) and (13), p. 11); the source's definition on p. 10 writes it as $\mathit{left}(T) = \mathit{right}(T')$ for a tile of type $T$ at $(i, j)$ and a tile of type $T'$ at $(i + 1, j)$.

## Remarks

The source's undecidability proofs reduce from the *rectangle tiling problem*, itself undecidable (p. 10). An instance consists of a finite set $\mathfrak{T}$ of *tile types* $T$, each carrying four colours $\mathit{up}(T)$, $\mathit{down}(T)$, $\mathit{left}(T)$ and $\mathit{right}(T)$, a distinguished tile type $I \in \mathfrak{T}$, and two colours $W$ (the wall) and $C$ (the ceiling); the question is whether, for some $N, M \in \mathbb{N}$, the $N \times M$ grid can be tiled with $\mathfrak{T}$ under further conditions that the source goes on to list (p. 10). An instance with a positive answer is said to *admit tiling* (p. 10).

## Depends on

- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Sources

- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query inseparability for ALC ontologies", *Artificial Intelligence* 272, pp. 1–51, 2019, doi:[10.1016/j.artint.2018.09.003](https://doi.org/10.1016/j.artint.2018.09.003); read in the authors' [copy of the journal version](https://www.doc.ic.ac.uk/~ebotoeva/papers/blrwz-AIJ-19.pdf), which carries the journal pagination; its numbering agrees with [arXiv:1902.00014v1](https://arxiv.org/abs/1902.00014v1): Section 4.1, p. 10 (the rectangle tiling problem), with the encoding of the rows of a tiling on pp. 10–11.
- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query-based entailment and inseparability for ALC ontologies", *Proceedings of the 25th International Joint Conference on Artificial Intelligence (IJCAI 2016)*, pp. 1001–1007, 2016, [proceedings PDF](https://www.ijcai.org/proceedings/2016/0146.pdf): the proof of Theorem 7, pp. 1003–1004, which calls the problem the $N \times M$-tiling problem.
