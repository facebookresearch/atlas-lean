# Hardwire all but one coordinate

Given a test on a $k$-tuple and a pivot $i$, fix the
coordinates before and after $i$ to the supplied values $w$. The resulting deterministic test
accepts its single argument precisely when the original test accepts the completed input.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.1, proof of Proposition 7.14, p. 226; the proof hardwires a prefix and suffix into the distinguisher without increasing its circuit size; here the resulting single-coordinate test is defined, without a cost model.
