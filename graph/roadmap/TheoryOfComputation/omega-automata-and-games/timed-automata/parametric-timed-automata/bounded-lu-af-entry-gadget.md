# Initial gadget for AF-emptiness of bounded L/U automata

The entry test in Figure 5(a) of André, Lime and Roux uses clocks $x,y$ and two rational parameters in $[0,1]$: a lower bound $a^-$ and an upper bound $a^+$. All clocks start at zero. The initial location $l_0$ and the intermediate location $l_1$ both have invariant $y\le a^+$. The exit $q_0$ has invariant $x\le 0$. A separate location $l_{\rm sink}$ has no outgoing edge.

There are three edges in the fragment:

- From $l_0$ to $l_1$, test $y\ge a^-$ and reset $x$.
- From $l_1$ to $q_0$, reset $y$ with no guard.
- From $l_0$ to $l_{\rm sink}$, test $a^-\le x\le 0$ and reset no clock.

Clocks not named in a reset keep their values. The exit $q_0$ is the first machine location in the proposed reduction.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)

## Proof depends on

None.

## Sources

- É. André, D. Lime and O. H. Roux, [“Reachability and liveness in parametric timed automata”](https://arxiv.org/pdf/2004.09171v4), *Logical Methods in Computer Science* 18(1):31 (2022), Definition 2.2 and Figure 5(a), p. 31:24, in the proof of Theorem 5.1.
