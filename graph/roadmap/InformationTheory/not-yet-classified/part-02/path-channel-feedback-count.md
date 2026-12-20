# Zero-error message counts for the noncyclic path channel

On the alphabet of $L$ consecutive symbols, an output is the input or its successor
when that successor exists. In $n$ uses the largest number of messages that
can be decoded with zero error is $\lceil L/2\rceil^n$, both with noiseless
causal feedback and with a fixed input word for each message. The formula
includes zero uses (one message); for the empty alphabet at positive
blocklength it gives zero messages.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part IV, Exercise IV.36(c), p. 471, asks to show the no-feedback capacity and asks what the feedback capacity is. The finite-blocklength converse, matching fixed code, and empty-alphabet convention are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
