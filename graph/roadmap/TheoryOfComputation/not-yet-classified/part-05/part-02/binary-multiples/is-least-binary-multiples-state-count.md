# Optimal state count for odd divisibility

For odd `m`, the least `n` admitting a DFA
on `Fin n` recognizing the binary multiples of `m` is `m`. Digits are most significant first;
leading zeros are allowed, and the empty input represents zero. This includes `m = 1`.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, §3.8.2, printed p. 14 (PDF p. 49), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives the special case `m = 5`; the odd-modulus formula is a generalization.
