# Strategies in Timer–Monitor games

A one-clock timed synthesis game consists of finite alphabets $T$ and $M$, a nondeterministic one-clock Büchi automaton $A$ over $T\times M$, and two choices of player: **Owner**, whose winning set is $L(A)$, and **Agent**, whose strategy is sought. Each choice is either Timer or Monitor; they need not coincide.

In round $i\geq1$, Timer chooses $(a_i,\tau_i)\in T\times\mathbb Q_{\geq0}$. Monitor observes this move and answers $b_i\in M$. With $t_i=\sum_{j=1}^i\tau_j$, the play is the infinite timed word $((a_i,b_i),t_i)_{i\geq1}$. Owner wins exactly the plays in $L(A)$; the other player wins the rest. Neither strict increase of timestamps nor divergence of time is required.

A Timer strategy maps the finite word $b_1\cdots b_{i-1}$, empty in the first round, to its next letter and delay. A Monitor strategy maps the nonempty timed history $(a_1,t_1)\cdots(a_i,t_i)$, **including the current move**, to its response. A strategy is winning if every play consistent with it is won by its player. Timed *reactive synthesis* asks whether Agent has a winning strategy, with no finite-memory restriction.

## Depends on

- [One-clock automata on rational timed words](rational-one-clock-specifications.md)

## Proof depends on

None.

## Sources

- S. Lasota, M. Lehaut, J. Parreaux and R. Piórkowski, [“One-Clock Synthesis Problems”](https://doi.org/10.4230/LIPIcs.STACS.2026.64), STACS 2026, §2, Definition 1 and the definitions of play, strategy and timed reactive synthesis on p. 64:5.
