# The quotient map inverts the canonical isomorphism

A deterministic automaton $M$ over an alphabet $\Sigma$ has states, a start state, a transition
function and a set of accepting states; it accepts the language $L(M)$. It is accessible when every
state is reached from the start state by some word, and state-separated when two states accepting
exactly the same words from them are equal. The transition monoid of $M$ is the monoid of the state
transformations $T_x : q \mapsto$ (the state reached from $q$ after reading $x$), over all words
$x$, with multiplication in reading order, $(f \cdot g)(q) = g(f(q))$, so that $T_{xy} = T_x \cdot
T_y$. The syntactic monoid of a language $L$ is the monoid of words modulo the syntactic congruence,
which identifies $u$ and $v$ when $xuy \in L \iff xvy \in L$ for all words $x, y$. For any automaton
$M$, the map from its transition monoid to the syntactic monoid of $L(M)$ sends the transformation
of a word $x$ to the syntactic class of $x$. If $M$ is accessible and state-separated, composing the
isomorphism from the syntactic monoid to the transition monoid with this map gives the identity of
the syntactic monoid. No finiteness of the states is assumed.
