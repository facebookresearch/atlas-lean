# Direct error reachability at the initial location of the EF reduction

Consider a parametric timed automaton with distinct parameters $a,b$ ranging over the rationals in $[0,1]$, an initial location $\ell_0$, and a distinct error location $e$ with no invariant constraint. Fix a parameter valuation for which the clock $x$ starts at zero and can reach any value in $[0,1)$ by delaying in $\ell_0$ before the first discrete step. Suppose there are two edges from $\ell_0$ to $e$, with guards $x=0\land x=a$ and $0\le x<1\land x=b$, respectively. A run whose first discrete step takes one of these two edges exists if and only if $a=0$ or $b<1$.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)

## Proof depends on

None.

## Sources

- É. André, D. Lime, and O. H. Roux, "Reachability and liveness in parametric timed automata", Logical Methods in Computer Science 18(1), article 31 (2022), doi:10.46298/lmcs-18(1:31)2022, arXiv:2004.09171v4, proof of Theorem 4.12, p. 31:21.
