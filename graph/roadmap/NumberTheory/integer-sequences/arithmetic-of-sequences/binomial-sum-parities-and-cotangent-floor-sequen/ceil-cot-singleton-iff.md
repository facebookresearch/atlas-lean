# Values taken once by the ceiling of $\cot(\pi/(2m))$

For $m \ge 1$ let
$g(m) = \lceil \cot(\pi/(2m)) \rceil$. Let $r \in \mathbb{N}$ and $m \ge 2$ be natural numbers. Then $m$ is the
only integer $m' \ge 1$ with $g(m') = r$ if and only if $g(m-1) = r - 1$, $g(m) = r$ and
$g(m+1) = r + 1$.

## Sources

- Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29 (2026), Article 26.1.8, Lemma 11 (`jis-2026-26.1.8-lem-11`).

The source assumes $r \ge 1$; the case $r = 0$ (where both sides are false since $g(m) \ge 1$ for $m \ge 2$) is derived here.
