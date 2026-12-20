# All, only, or exactly the final states

In an NFA with finitely many states, let $R(w)$
be the states reachable on $w$ and $A$ its final states. Each of $A\subseteq R(w)$,
$R(w)\subseteq A$, and $R(w)=A$ specifies a regular language. None of the tests requires
that an accepting run exist.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 2(a–c), pp. 15–16, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for regularity under containment in either direction and equality with the accepting set. The proof here allows any initial set and an arbitrary alphabet.
