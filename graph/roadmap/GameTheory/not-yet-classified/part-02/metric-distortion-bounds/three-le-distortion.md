# No deterministic rule on two candidates and an even number of voters has distortion below 3

Let $V$ be a finite set
of voters, of even positive size, and $C$ a set of two candidates. A pseudometric $d$ on the
disjoint union $V \sqcup C$ places the voters and candidates, and a ranking profile $\sigma$, in
which each voter $v$ ranks the candidates by a strict total order $\succ_v$, is consistent with
$d$ if $d(v, a) < d(v, b)$ implies $a \succ_v b$. The social cost of a candidate $c$ is
$\mathrm{SC}(c, d) = \sum_{v \in V} d(v, c)$. A deterministic voting rule $f$ chooses a candidate
$f(\sigma)$ for each profile, and its distortion $\mathrm{dist}(f)$ is the supremum, over the
profiles $\sigma$ and the pseudometrics $d$ consistent with them, of
$\mathrm{SC}(f(\sigma), d) / \min_c \mathrm{SC}(c, d)$, in $[0, \infty]$, with $0/0 = 1$ and
$x/0 = \infty$ for $x > 0$. Then for every deterministic voting rule $f$ and every
$\varepsilon > 0$ there are a profile $\sigma$ and a pseudometric $d$ consistent with it, with
$\min_c \mathrm{SC}(c, d) > 0$, for which
$\mathrm{SC}(f(\sigma), d) \ge (3 - \varepsilon) \min_c \mathrm{SC}(c, d)$, and
$\mathrm{dist}(f) \ge 3$.

## Sources

- derived here, for Theorem 4 and its proof of E. Anshelevich, O. Bhardwaj, E. Elkind, J. Postl and P. Skowron, *Approximating optimal social choice under metric preferences*, Artificial Intelligence 264 (2018) 27–51 (the accepted manuscript, read on the Oxford University Research Archive), Section 3 (p. 8 of the manuscript), which are stated there for voting rules defined on every election.
