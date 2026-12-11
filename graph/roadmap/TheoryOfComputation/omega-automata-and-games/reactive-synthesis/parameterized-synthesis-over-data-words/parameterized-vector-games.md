# Parameterized vector games on bounded action counts

A parameterized vector game consists of a finite partitioned alphabet $A=A_{\mathrm s}\uplus A_{\mathrm e}$, a bound $B\in\mathbb N$ and a finite acceptance condition $F$. Its locations are the vectors $\ell\in\{0,\ldots,B\}^A$. A configuration gives the number of system-only, environment-only and shared tokens at every location. Each member of $F$ specifies, for every location and each of the three types, a test “exactly $n$” or “at least $n$” on that count, with $n\in\mathbb N$. A configuration is accepting if it satisfies all tests of at least one member of $F$.

In one move System may redistribute system-only and shared tokens. Each token moved from $\ell$ to $\ell'$ must keep the coordinates of environment actions unchanged and may only increase (or keep) the coordinates of system actions. Environment has the symmetric move on environment-only and shared tokens. A move specifies how many tokens of each type go between each pair of locations; it cannot send out more than are present. Tokens not moved stay where they are.

A play starts with System and alternates. Each System move must end in an accepting configuration; each Environment move must end in a nonaccepting one. A System strategy prescribes an applicable accepting move initially and may prescribe such moves on later histories. It wins if every maximal finite play consistent with it ends in an accepting configuration; maximal means there is no strictly longer consistent play extending it.

For a triple $k=(k_{\mathrm s},k_{\mathrm e},k_{\mathrm{se}})$ of natural numbers, initially all tokens of the three types are at the all-zero location. The set $\mathrm{Win}(G)$ consists of the triples from which System has a winning strategy. For fixed sets $N_{\mathrm s},N_{\mathrm e},N_{\mathrm{se}}\subseteq\mathbb N$, the game problem asks, given $G$, whether $\mathrm{Win}(G)$ meets $N_{\mathrm s}\times N_{\mathrm e}\times N_{\mathrm{se}}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, [Parameterized Synthesis for Fragments of First-Order Logic over Data Words](https://doi.org/10.1007/978-3-030-45231-5_6), FoSSaCS 2020, §4.2, the coordinate description of moves immediately before Definition 9, Definitions 9–10, and “Plays” and “Strategies”.
