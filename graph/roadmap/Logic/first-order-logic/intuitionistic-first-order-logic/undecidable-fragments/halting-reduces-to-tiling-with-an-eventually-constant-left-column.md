# Halting reduces to tiling with an eventually constant left column

Let $M$ be a Turing machine and let $T_M$ be the tile set constructed from $M$, with distinguished tiles $t_0$ and $t_1$. Then $M$ halts on the blank tape if and only if there exists a $T_M$-tiling satisfying (T1), (T2), (T3) and (T4) in the sense of [Tiling with a fixed origin and an eventually constant left column](tiling-with-a-fixed-origin-and-an-eventually-constant-left-column.md).

## Depends on

- [Tiling with a fixed origin and an eventually constant left column](tiling-with-a-fixed-origin-and-an-eventually-constant-left-column.md)

## Proof depends on

None.

## Expansion

- Define the Turing machine model with blank-tape halting (Rybakov, Section 10).
- Define the tile set $T_M$ with distinguished tiles $t_0$ and $t_1$ (Rybakov, Section 10).
- Prove that there is a unique $T_M$-tiling $f$ satisfying (T1) to (T3), and that for every $k \in \mathbb{N}$ the $k$th configuration $C_k$ of the computation of $M$ on the blank tape is the sequence of top colors $U(f(0,k))\,U(f(1,k))\,U(f(2,k))\dots$ (Rybakov, Lemma 10.1).

## Sources

- M. Rybakov, "Superintuitionistic predicate logics of linear Kripke frames: undecidability with two individual variables", *Annals of Pure and Applied Logic* 177(10), 2026, article 103811, doi:10.1016/j.apal.2026.103811; read as arXiv:2505.00531v2, <https://arxiv.org/abs/2505.00531v2>: Lemma 10.1 and Proposition 10.2 of arXiv:2505.00531v2.
