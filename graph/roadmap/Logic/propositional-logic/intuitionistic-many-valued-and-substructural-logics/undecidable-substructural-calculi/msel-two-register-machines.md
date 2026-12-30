# Two-register machines with a labelled halt transition

A two-register Minsky machine in Chaudhuri's encoding consists of a nonempty finite state set $Q$, a distinguished state $\ast\in Q$, a set $\mathcal C$ of configurations and a labelled transition relation on $\mathcal C$. A configuration $(q,v)$ gives a state $q\in Q$ and a valuation $v:\{a,b\}\to\mathbb N$ of the two registers. From any one configuration there is at most one pair of instruction label and successor configuration.

Every transition changes state. For $q,r\in Q$ with $q\ne r$ and $x\in\{a,b\}$, the following instructions go from $q$ to $r$ and leave the other register unchanged:

- $\mathrm{incr}_x$ adds one to $v(x)$.
- $\mathrm{decr}_x$ requires $v(x)>0$ and subtracts one from $v(x)$.
- $\mathrm{isz}_x$ requires $v(x)=0$ and leaves it at zero.

The remaining label is $\mathrm{halt}$. Its transitions take $(q,v)$ with $q\ne\ast$ to $(\ast,\mathbf 0)$, where $\mathbf 0$ sets both registers to zero.

A trace records the successive instruction labels on a finite path. The machine halts from $c_0\in\mathcal C$ when a trace takes $c_0$ to $(\ast,\mathbf 0)$. Getting stuck at any other configuration does not count as halting.

## Depends on

None.

## Proof depends on

None.

## Sources

- K. Chaudhuri, “Undecidability of Multiplicative Subexponential Logic”, LINEARITY 2014, *EPTCS* 176 (2015), pp. 1–8, [arXiv:1502.04769v1](https://arxiv.org/abs/1502.04769v1), §2.2, Definition 3, transition schemes (1) and the paragraph on determinism and halting, p. 3.
