# Real-time Büchi automata with blind counters

Fix $k\ge 1$. A nondeterministic real-time Büchi automaton with $k$ blind counters has finite states $K$, a finite input alphabet $X$, an initial state $q_0$, accepting states $F\subseteq K$, and a transition relation

$$
\Delta\subseteq K\times X\times\{0,1\}^k\times K\times\{-1,0,1\}^k.
$$

At state $q$ with counters $c\in\mathbb N^k$, a transition $(q,a,i,q',j)$ reads the single letter $a$, moves to $q'$ and replaces $c$ by $c+j$. It applies exactly when $i_m=1$ if and only if $c_m>0$, for each $m$. A transition with $i_m=0$ must have $j_m\ge 0$. **Blindness** means that whenever such a transition is present, changing just that zero bit to one leaves a transition with the same letter, states and update. An attempted decrement can block at zero; a transition cannot require zero as opposed to a positive value.

The accepted language $L(\mathcal P)\subseteq X^\omega$ consists of the infinite words having a run from $(q_0,0,\ldots,0)$ that visits $F$ infinitely often. In the Petri-net interpretation, unbounded places supply the blind counters, bounded-place markings supply finite control, and transition labels supply the input letters.

## Depends on

- [Real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md)
- [Büchi acceptance condition](../../emptiness-of-b-chi-automata/mem-language-iff.md)
- [Place/transition Petri nets](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/place-transition-petri-nets.md)

## Proof depends on

None.

## Sources

- O. Finkel and M. Skrzypczak, “On the Expressive Power of Non-deterministic and Unambiguous Petri Nets over Infinite Words,” *Fundamenta Informaticae* 183(3–4), 243–291 (2021), [journal](https://doi.org/10.3233/FI-2021-2088), [arXiv:2107.04025v2](https://arxiv.org/abs/2107.04025v2), §1 (labeled Petri nets), §2.1 and Definition 2.1.
