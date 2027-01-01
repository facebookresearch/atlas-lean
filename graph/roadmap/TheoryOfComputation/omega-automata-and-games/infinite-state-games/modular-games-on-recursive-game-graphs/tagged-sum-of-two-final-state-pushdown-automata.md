# Tagged sum of two final-state pushdown automata

Let $P_1,P_2$ be [pushdown automata](../../../automata-and-formal-languages/context-free-grammars-and-parsing/pushdown-automata/pda.md)
over the same finite alphabet $\Sigma$, with finite state sets and stack alphabets.
Equip each $P_i$ with a set $F_i$ of final states. Its [language accepted by final state](../../../../ComputerScience/program-logics-and-verification/testing-and-runtime-verification/supervisory-control-of-discrete-event-systems/accepts-by-final-state.md)
is $L_i$: some finite run must consume the whole word and end in $F_i$, with arbitrary
remaining stack. Each [step](../../../automata-and-formal-languages/context-free-grammars-and-parsing/pushdown-automata/step.md),
including an $\varepsilon$-move, replaces the top symbol by a list written top first.
There is no step from an empty stack.

Take pairwise distinct letters $a_1,a_2,\sharp$ outside $\Sigma$. The **tagged sum** $P$
over $\Sigma\cup\{a_1,a_2,\sharp\}$ also accepts by final state. It uses disjoint copies
of the two state sets and stack alphabets, fresh prefix states, a fresh initial stack
symbol $\bot$ and a fresh state $q_f$. Its only moves are as follows.

- Each of the four prefix steps is forced by its letter. From its initial state $P$
  reads $\sharp a_i\sharp\sharp$ for $i\in\{1,2\}$. The first three moves leave
  $\bot$ in place. The control remembers $i$ from the second move.
  The fourth replaces $\bot$ by the initial stack symbol of $P_i$ above $\bot$ and
  enters the initial state of $P_i$.
- On a top symbol of that copy it has the letter and $\varepsilon$-moves of $P_i$,
  with all states and stack symbols tagged by $i$. No simulated move is available
  when $\bot$ is exposed.
- From each copied state in $F_i$, a move on $\sharp$ leaves the top symbol unchanged
  and goes to $q_f$, for every top symbol including $\bot$. Only $q_f$ is final and it
  has no outgoing moves.

**Lemma.** This construction is effective and

$$
L(P)=\bigcup_{i=1}^2\{\sharp a_i\sharp\sharp w\sharp : w\in L_i\}.
$$

In particular, the test for $w=\varepsilon$ is made after the four-letter prefix,
allowing any finite number of simulated $\varepsilon$-moves, including zero.
If both inputs are [deterministic](../../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md)
and have no $\varepsilon$-moves, then $P$ is deterministic and has no $\varepsilon$-moves.

## Remarks

The source's claims beyond the statement above. The original reduction leaves the acceptance
condition implicit and asserts preservation of determinism without the restriction on
$\varepsilon$-moves (§3, pp. 264–265) (not read; unverified).

## Expansion

State the finite transition table and its language identity, including runs that empty
the simulated stack. Treat preservation of determinism together with the absence of
$\varepsilon$-moves.

## Depends on

- [Pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/pushdown-automata/pda.md)
- [One step of a pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/pushdown-automata/step.md)
- [Language accepted by final state](../../../../ComputerScience/program-logics-and-verification/testing-and-runtime-verification/supervisory-control-of-discrete-event-systems/accepts-by-final-state.md)
- [Deterministic pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md)

## Proof depends on

None.

## Sources

- Derived here: the construction with a fresh bottom symbol, its language and its determinism for $\varepsilon$-free deterministic inputs.
- Context only: I. De Crescenzo, S. La Torre and Y. Velner, *Visibly pushdown modular games*, in *GandALF 2014*, Electronic Proceedings in Theoretical Computer Science 161 (2014), 260–274, doi:10.4204/EPTCS.161.22, <https://arxiv.org/abs/1408.5969v1>, §3, pp. 264–265 (pushdown automata and the construction before Theorem 1, Figure 2) (not read; unverified).
