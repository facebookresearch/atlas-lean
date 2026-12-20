# Type-dependent reference outputs limit a code's average success

Encode one of $M>0$ equiprobable messages by a length-$n$ word over a finite nonempty alphabet.
Suppose a reference channel chooses its law on a finite output alphabet using only the word's
type (its letter counts). Under any randomized decoder, $M$ times average success is at most
the number of different types actually used by the encoder. In particular this is at most
$(n+1)^{\max\{k-1,0\}}$ for an input alphabet of size $k\ge1$. A fixed-composition code has only one
possible reference law, giving success at most $1/M$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §22.3, p. 429, bounds success by counting output laws for a particular type-dependent product reference and gives the single-law case. This formalization proves the bound in terms of the number of types actually used, for any type-dependent reference and randomized decoder. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
