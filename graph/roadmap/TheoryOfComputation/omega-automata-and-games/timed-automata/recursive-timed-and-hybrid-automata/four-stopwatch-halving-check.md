# Checking a halving delay with four glitch-free stopwatches

In the four-stopwatch $\mathrm{Div}(y,2)$ component, $y$ holds $\beta$, with $0<\beta\le 1$, $z$ is the urgency stopwatch and $u$ is scratch space. Achilles resets $u$ and lets it tick alone for a delay $t\ge 0$. The first check, entered with $y=\beta$, $u=t$ and $z=0$, can reach its success exit exactly when $t=\beta/2$. If the tortoise skips that check and $t=\beta/2$, Achilles resets $y$ and lets it tick alone for a second delay $t'\ge 0$. The second check, entered with $y=t'$ and $u=t$, can reach its success exit exactly when $t'=t$.

## Proof sketch

The first check resets its working stopwatch $x$ to zero. In the component called $M_u$, the stopwatches $y,x,u$ tick until $u=1$; then $u$ is reset and only $x,u$ tick until $x=1$. Resetting $x$ leaves $u=t$ and increases $y$ by $1-t$. Two calls therefore meet the guard $y=2$ precisely for $\beta+2(1-t)=2$. In the second check only $y,u$ tick and the exit guard requires both to be $1$. These checks use rates $0$ and $1$ rather than saving a selected subset of clocks at a call. The first check can overwrite $x$: it ends at a challenge target, not at the next simulated instruction.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)

## Proof depends on

None.

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, [“Improved Undecidability Results for Reachability Games on Recursive Timed Automata”](https://doi.org/10.4204/EPTCS.161.21), *GandALF 2014*, EPTCS 161, §4.2, proof of Lemma 2, pp. 257–258, Figure 4 (the two checks after the delay in $u$ and the delay in $y$).
