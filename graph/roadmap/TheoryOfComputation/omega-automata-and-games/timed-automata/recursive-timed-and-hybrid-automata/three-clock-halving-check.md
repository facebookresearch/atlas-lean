# Checking a halving delay with three clocks

Consider the $\mathrm{Div}(y,2)$ component of Krishna, Manasa and Trivedi with unit-rate clocks $x,y,z$. It starts with $y=\beta$, $0<\beta\le 1$, and $z=0$. Achilles chooses a delay $t\ge 0$ stored in $x$. Starting the first check with $(x,y,z)=(t,\beta,0)$, its success exit is reachable exactly when $t=\beta/2$. If the tortoise skips this check and $t=\beta/2$, Achilles chooses a second delay $t'\ge 0$, stored in $y$. Starting the second check with $(x,y)=(t,t')$, its success exit is reachable exactly when $t'=t$.

## Proof sketch

The first check invokes the same component twice, passing $x$ and $z$ by value. In each invocation $x$ must reach $1$. On return $x$ is restored to $t$ and $y$ has advanced by $1-t$. The exit guard requires $y=2$, that is, $\beta+2(1-t)=2$. The second check instead lets both clocks run to a common guard $x=y=1$. With the correct first delay they reach it together precisely when the second delay agrees. If neither check is taken, the two correct delays sum to $\beta$; the call to $\mathrm{Div}(y,2)$ returns $y=\beta/2$ and restores the caller's $x,z$.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)

## Proof depends on

None.

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, [“Improved Undecidability Results for Reachability Games on Recursive Timed Automata”](https://doi.org/10.4204/EPTCS.161.21), *GandALF 2014*, EPTCS 161, §4.1, proof of Lemma 1, pp. 254–256, Figure 3 (the two checks following the calls to $D$).
