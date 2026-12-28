# Metric distortion of a randomized voting rule

Let $V$ and $C$ be finite voter and candidate types. A rule $f$ assigns a probability mass
function on $C$ to each profile $\sigma$ of strict total rankings of $C$ by the voters. Write
$S_d(c)=\sum_{v\in V}d(v,c)$ for the social cost of candidate $c$ in a pseudometric $d$ on
$V\sqcup C$. The distortion is the supremum over all such profiles and all pseudometrics
consistent with them of $(\sum_{c\in C}f(\sigma)(c)S_d(c))/\inf_{c\in C}S_d(c)$. The ratio
is taken in $[0,\infty]$ with $0/0=1$ and $x/0=+\infty$ for $x>0$.

## Sources

- introduced here, for the distortion of a randomized social choice function of E. Anshelevich and J. Postl, *Randomized social choice functions under metric preferences*, Journal of Artificial Intelligence Research 58 (2017) 797–827 (the arXiv version 1512.07590v2, read on arXiv), Section 2, "Preliminaries" (pp. 6–7 of that version), which is stated there profile by profile, as the inner supremum, for finite sets of agents and alternatives, with the expected social cost as the numerator and no convention for a zero denominator.
