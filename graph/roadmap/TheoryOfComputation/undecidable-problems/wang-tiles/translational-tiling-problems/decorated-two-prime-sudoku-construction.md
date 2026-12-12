# The decorated two-prime Sudoku construction

Greenfeld and Tao's construction uses two distinct primes $p_1,p_2>48$ and a domino set $(W,R_1,R_2)$ with nonempty finite pip set $W$. The board has width $N=p_1^2p_2^2$. A digit consists of a nonzero residue modulo each prime and a pip in $W$. The decoration is the pip in the third coordinate. The local rule reads it from a domino function only when both valuations lie within the bounds below. In the forward construction of Proposition 5.2, a nonzero row index $m$ carries the pip at $(\nu_{p_1}(m),\nu_{p_2}(m))$. At $m=0$ that pair is $(+\infty,+\infty)$, outside $\mathbb N^2$; the construction assigns it an arbitrary pip in $W$.

In Definition 5.1, the two residue coordinates of an allowed word use the **same** integer affine form $an+b$, nondegenerate modulo each prime. For $\ell=1,2$, set $t_\ell=1$ if $p_\ell$ does not divide $a$, and $t_\ell=0$ otherwise. The local decoration is read from a domino function on $[0,t_1]\times[0,t_2]$ at the pair of valuations when both are within these bounds. The $\ell$th residue records the last nonzero base-$p_\ell$ digit of $an+b$ when its valuation is at most $t_\ell$. Here the valuation at zero is $+\infty$.

## Depends on

- [The quadrant tiling problem](../quadrant-tiling/quadrant-tiling-problem.md)
- [Sudoku puzzles with a periodic initial condition](sudoku-puzzles-with-a-periodic-initial-condition.md)

## Proof depends on

- [Single-prime structure in the decorated Sudoku construction](single-prime-structure-of-sudoku-solutions.md)
- [Equivalent board domains for domino solvability](equivalent-board-domains-for-domino-solvability.md)
- [Simultaneous integer congruences for coprime moduli](../../../../NumberTheory/congruences/covering-systems/minimum-modulus-of-covering-systems/exists-lift-mod-eq.md)
- [Affine invariance of Sudoku line rules, including shears](affine-invariance-of-sudoku-line-rules.md)

## Expansion

The proof of Proposition 5.2 combines congruences for the two distinct prime powers by the Chinese remainder theorem. In the reverse direction a shear $(n,m)\mapsto(n,m+Dn+E)$ normalizes the resulting affine data while preserving the line rule and nonconstancy in each column. Proposition 5.2 identifies quadrant solvability with existence of a decorated solution in which **each** of the first two coordinates is nonconstant in **every** column. The last part of §5 enforces that requirement by an initial condition of period $q=p_1p_2$: a residue $c$ and digit $(b_1,b_2,w)$ are allowed if $c$ is not coprime to $q$, or if $b_\ell=c\bmod p_\ell$ for both $\ell$. A further expansion should separate the single-prime structure results, the construction and recovery of the domino function, and the proof of this initial-condition criterion.

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), Definitions 4.1, 4.3 and 4.5, Theorems 4.6 and 4.7, Definition 5.1, Proposition 5.2 and the period-$p_1p_2$ condition following its proof.
