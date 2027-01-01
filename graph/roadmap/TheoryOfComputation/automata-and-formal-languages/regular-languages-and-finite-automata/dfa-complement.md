# Complementation of a deterministic automaton

Let $M$ be a deterministic automaton over an alphabet $\Sigma$, with state set $Q$, accepting
set $F \subseteq Q$ and accepted language $L$. Neither $Q$ nor $\Sigma$ need be finite.

The automaton with the same start state and total transition function as $M$ but accepting set
$Q \setminus F$ recognizes $\Sigma^* \setminus L$, where $\Sigma^*$ includes the empty word.
