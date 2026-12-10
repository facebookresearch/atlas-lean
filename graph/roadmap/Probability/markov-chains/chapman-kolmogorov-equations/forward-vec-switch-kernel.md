# Uniform switching after $n$ steps

For a finite set of states, a finite set $T$, a weight
$\rho$ in a commutative ring, $v : S \to R$ with $v(s) = 0$ for every $s \notin T$,
$n \in \mathbb{N}$ and a state $s$, the forward vector of $v$ under $n$ steps of the uniform
switching kernel of $T$ and $\rho$ is

$$\alpha_n(s) = \begin{cases} (1 - \rho)^n v(s) + c_n \sum_{s'} v(s') & s \in T, \\
  0 & s \notin T, \end{cases}$$

where $c_n$ is `switchCoeff ρ |T| n`.

## Sources

- Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Eq. (6) (the polynomials $f_s$ and $f_t$ account for the $\ell$ base pairs of a node).
