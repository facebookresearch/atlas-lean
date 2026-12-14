# A finite automaton with the cardinality minimality property has a unique state bijection with the Nerode classes sending the state reached by each word to that word's class

Let $\Sigma$ be an alphabet and $L$ a language over it. Two words $x, y$ are Nerode equivalent for
$L$ when $xz \in L \iff yz \in L$ for every word $z$; the Nerode classes of $L$ are the equivalence
classes. Two constructions of these classes are used here: the quotient of words by the Nerode
relation built directly, and the Nerode quotient of the general automata framework; the two have the
same classes. The comparison takes the alphabet in the lowest universe of types, as the framework's
quotient requires; the states may lie in a larger universe. A deterministic automaton given by a
transition function, a start state and a set of accepting states can also be viewed as a
deterministic automaton of the general framework, with the same states, start state, transitions and
acceptance.

In that framework an automaton $M$ is minimal for $L$ when it recognizes $L$ and $|Q| = |N_L|$,
where $Q$ is the set of states of $M$, $N_L$ is the set of Nerode classes of $L$, and $|S|$ denotes
the number of elements of a set $S$ as a natural number, taken to be $0$ when $S$ is infinite. This
cardinality-based predicate asks only for equal counts; it does not provide a bijection between
states and Nerode classes. Because of the convention for infinite sets, it also holds for an
automaton with infinitely many states that recognizes a language with infinitely many Nerode
classes.

Let $M$ be a deterministic automaton with finitely many states that, viewed in the general
framework, is minimal for the language $L(M)$ it accepts. Then there is exactly one bijection $e$
from the states of $M$ to the Nerode classes of $L(M)$, in the direct construction, that sends the
state reached by $x$ to the Nerode class of $x$, for every word $x$.

The bijection is constructed here, not taken from the minimality predicate, which supplies only
equal counts. Since $M$ is finite, $L(M)$ is regular and has finitely many Nerode classes. The
general framework's uniqueness theorem for minimal automata of a regular language then gives exactly
one bijection from the states onto its Nerode quotient with the stated property, and composing it
with the canonical identification of the two constructions of Nerode classes gives $e$.
