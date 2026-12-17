# Recursive majority outcome

For natural $r,h$, assign a Boolean sign to each length-$h$ address in the complete tree with
$2r+1$ children per internal node. The output is the root sign obtained by strict majority
at every node; true means positive. Depth zero returns the sole leaf's sign, and branching
one passes its only child's value through.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 9.2, p. 177, asks for the probability of a root change upon a specified leaf flip in the odd-arity tree. This address-based evaluator is defined here.
