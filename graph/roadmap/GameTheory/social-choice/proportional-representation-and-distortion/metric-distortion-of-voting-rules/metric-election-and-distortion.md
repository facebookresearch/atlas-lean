# Metric distortion of a deterministic voting rule

Let $V$ be a finite voter type and $C$ a candidate type. A rule $f$ assigns a candidate to each
profile $\sigma$ of strict total rankings of $C$ by the voters. Its distortion is the supremum
over all such $\sigma$ and all consistent pseudometrics $d$ on $V\sqcup C$ of
$\mathrm{SC}(f(\sigma),d)/\inf_{c\in C}\mathrm{SC}(c,d)$. Here $\mathrm{SC}$ is the sum of voter
distances, and the ratio is taken in $[0,\infty]$ with $0/0=1$ and $x/0=+\infty$ for $x>0$.

## Sources

- introduced here, for the distortion of a voting rule of E. Anshelevich, O. Bhardwaj, E. Elkind, J. Postl and P. Skowron, *Approximating optimal social choice under metric preferences*, Artificial Intelligence 264 (2018) 27–51 (the accepted manuscript, read on the Oxford University Research Archive), Section 2, Definition 3 (p. 7 of the manuscript), which is stated there profile by profile, as the inner supremum, for finite sets of agents and alternatives and for voting rules that output a non-empty set of winners, with the largest social cost of a winner as the numerator.
