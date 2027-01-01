# VASS Markov decision processes

Markov decision processes induced by vector addition systems with states, in which a controller and a random player share the moves; their qualitative reachability problems are undecidable in dimension two.

- [Sure, almost-sure and limit-sure winning in VASS-MDPs form a strict hierarchy](vass-markov-decision-processes-and-qualitative-r.md)
- [Qualitative reachability in two-dimensional VASS Markov decision processes is undecidable](qualitative-reachability-in-two-dimensional-vass.md)

## Conventions

A *Markov decision process* $M = (C, C_1, C_P, A, \to, p)$ has a countable set $C$ of configurations partitioned into configurations $C_1$ of Player 1 and
$C_P$ of the probabilistic player, actions $A$, a transition relation $\to \subseteq C \times A \times C$, and probability distributions $p(c)$ on the successors of the
configurations $c \in C_P$ that are not deadlocks, a *deadlock* being a configuration with no successor under $\to$. A play is maximal if it is infinite or ends in a deadlock. A strategy of Player 1 maps each finite play ending in a
non-deadlocked configuration of $C_1$ to a successor; for a strategy $\sigma$ and an initial configuration $c_0$, $\mathrm{Out}(M, c_0, \sigma)$ is the set of maximal plays from
$c_0$ that respect $\sigma$, and $\mathbb{P}(M, c_0, \sigma, \cdot)$ the induced probability measure.

For the VASS decision problems, an instance consists of the finite tables (integer vectors and weights written in binary), an initial configuration and a target control state.
See [Model](../model.md), [Enabled](../enabled.md) and [Random Move](../random-move.md) for the tables and transition probabilities, and
[Deadlock Free](../deadlock-free.md), [Is PVASS](../is-pvass.md) and [Is One VASS](../is-one-vass.md) for the restrictions on them.
[Event](../event.md) gives the reachability and repeated reachability objectives, with winning conditions [Sure](../sure.md), [Almost Sure](../almost-sure.md) and [Limit Sure](../limit-sure.md).

## Sources

- P. A. Abdulla, R. Ciobanu, R. Mayr, A. Sangnier and J. Sproston, "Qualitative analysis of VASS-induced MDPs", FoSSaCS 2016, LNCS 9634, pp. 319–334 (not read; unverified); arXiv:1512.08824v2, Section 2, Definitions 1–3 and Section 2.3 (not read; unverified).
