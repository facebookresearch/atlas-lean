# Reachable states of the determinization

On a word over $a,b$ (false,true), start the subset machine at mask three and fold the two
transition columns from left to right. Its mask represents exactly the native epsilon-NFA
reachable set. The masks reached by some word are precisely zero, three, six, and seven;
these are reached already by $b$, the empty word, $ab$, and $a$, respectively.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §2.5, pp. 45–48, starts at the silent closure, gives the transition table and removes four unreachable subsets. Here the set equality is proved on arbitrary finite words.
