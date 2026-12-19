# Discarded-number block

Let $\eta$ be real, let $A$ and $B$ be states on the `n`-mode Fock
space (the first and second input ports), let $k$ and $l$ be retained output occupations (a row
and a column) and let $e$ be a discarded occupation, all in $\mathbb N^n$. The block is

$$
\beta(k,l,e) = \sum_{a \le k+e} \sum_{a' \le l+e}
\kappa_\eta(k, e; a, k+e-a)\, A[a,a']\, B[k+e-a,\, l+e-a']\, \kappa_\eta(l, e; a', l+e-a'),
$$

where $a$ and $a'$ run over the first-input occupations bounded coordinatewise by $k + e$ and
$l + e$, the second-input occupations $k + e - a$ and $l + e - a'$ are the coordinatewise
complements, $\kappa_\eta$ is the multimode amplitude `coefficient η` (its arguments: retained
output, discarded output, first input, second input), cast from `ℝ` to `ℂ`, and $A[\cdot,\cdot]$ and
$B[\cdot,\cdot]$ are the number-basis entries of the operators of $A$ and $B$. Both sums are finite;
for zero modes each has the single empty term.
