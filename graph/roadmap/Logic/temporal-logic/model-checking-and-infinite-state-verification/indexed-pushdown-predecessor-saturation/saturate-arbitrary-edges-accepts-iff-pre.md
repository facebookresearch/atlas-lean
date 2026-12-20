# Saturate Arbitrary Edges accepts iff pre Star

The indexed algorithm for arbitrary finite rules recognizes exactly the original `preStar`
language when its edge result is paired with the original final states. The list `base` enumerates
exactly `A.edges`, with duplicates allowed. The input automaton must not have an edge into a
control location.
