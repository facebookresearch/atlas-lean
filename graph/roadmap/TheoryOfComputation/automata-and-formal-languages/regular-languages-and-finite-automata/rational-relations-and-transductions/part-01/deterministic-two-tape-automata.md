# Deterministic two-tape automata on finite words

A *deterministic two-tape automaton* $A$ has a finite state set $Q$, a start state $q_0\in Q$, final states
$F\subseteq Q$ and finite nonempty alphabets $\Sigma,\Gamma$. Its two read-only tapes hold $x\in\Sigma^*$ and
$y\in\Gamma^*$, each followed by a marker $\bot\notin\Sigma\cup\Gamma$. Each head starts at the first symbol on
its own tape, which is the marker if the word is empty.

Until both heads see the marker, the current state and **both** scanned symbols uniquely determine the next state
and which heads advance. At least one head must advance, each advancing head moves one position to the right,
and a head at the marker must stay put. When both heads see the marker the run stops, with no further move.
The relation $L(A)$ consists of the pairs $(x,y)$ for which this terminal state belongs to $F$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Burjons, Frei and Raszyk (§I, pp. 2–3) note that the output
head can keep moving while the input head waits. For instance, a deterministic two-tape automaton can accept
$\{(0,0^i):i\in\mathbb N\}$, with infinitely many outputs for one input. The authors identify the relations
of nondeterministic two-tape automata with those of transducers allowed to emit output without consuming input
($\lambda$-transitions). For a finite-valued deterministic two-tape automaton they describe a simulation by an
[NFT without such transitions](finite-valued-transducers.md) after dropping the pairs with empty input.

## Sources

- E. Burjons, F. Frei and M. Raszyk, *From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata*, LICS 2021, read in [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), §I, Figure 1 and discussion on pp. 2–3; §II, Definition 2 and the computation convention immediately following it.
