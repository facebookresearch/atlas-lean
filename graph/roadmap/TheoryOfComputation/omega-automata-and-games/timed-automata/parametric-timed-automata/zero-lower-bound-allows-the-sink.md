# A zero lower bound permits a maximal run that misses the machine entry

In the [initial gadget](bounded-lu-af-entry-gadget.md), let the lower-bound parameter be $a^-=0$ and let the upper-bound parameter $a^+$ be any rational number in $[0,1]$. There is a maximal run from $l_0$ that does not visit the exit $q_0$. Thus $q_0$ is not unavoidable at this valuation: it is not the case that every maximal run visits $q_0$.

## Proof

The edge from the initial location to $l_{\rm sink}$ can be taken immediately: the initial clock value $x=0$ meets its guard $a^-\le x\le 0$. The sink has no outgoing edge. The run ending there is therefore maximal and never visits $q_0$.

## Depends on

- [Initial gadget for AF-emptiness of bounded L/U automata](bounded-lu-af-entry-gadget.md)
- [Parametric timed automata](parametric-timed-automata.md)

## Proof depends on

No additional prerequisites.

## Sources

- É. André, D. Lime and O. H. Roux, [“Reachability and liveness in parametric timed automata”](https://arxiv.org/pdf/2004.09171v4), *Logical Methods in Computer Science* 18(1):31 (2022), §2.2.2 (maximal runs), §2.4.1 (unavoidability), and the proof of Theorem 5.1, Figure 5(a) and case (1), p. 31:24.
