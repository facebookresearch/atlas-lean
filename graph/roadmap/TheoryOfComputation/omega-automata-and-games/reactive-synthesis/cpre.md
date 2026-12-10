# Controllable predecessor of a game structure

For a set $S$ of states, $\mathrm{Cpre}(S)$
is the set of states $s$ such that for every input $x$ allowed by $\rho_e$ at $s$ there is an
output $y$ allowed by $\rho_s$ at $s$ after $x$ with $(x, y) \in S$.

The source defines this operator for finite game structures; here the game structure may be any.

## Sources

- R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1) designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors' preprint of 25 May 2011 (the version read): Section 3.1 (the operator written there as a diamond inside a circle).
