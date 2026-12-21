# Advice sufficient to identify a distinguished row

For each output event $T$, the
advice decoder supplies one row per advice value. Any row whose output hits $T$ with
probability strictly above its uniform density plus $e$ must occur among those reconstructions.
Seeds and output symbols are uniform on their finite alphabets; division by zero is zero.
Different events need not use the same decoder table. There is no computation bound.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, Proposition 7.72, pp. 266–267; the unrestricted-time criterion bounds each event’s list by 2ᵏ. Here advice enumerates all rows with strictly positive excess above ε.
