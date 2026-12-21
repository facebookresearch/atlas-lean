# The six-instruction checker accepts exactly balanced-parenthesis words

Starting from the bottom symbol, the machine reaches empty input and empty stack together if
and only if every prefix has at least as many opens as closes and the totals are equal. Thus
closing too early is rejected even when the final counts agree, while several completed groups
of parentheses may legally be concatenated.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §3.6.1, pp. 116–117, gives this characterization and its one-state pushdown construction. Both directions here use the displayed head moves and actual stack contents.
