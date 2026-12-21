# Two adaptive writes cannot compute parity of majorities at width at least two

For three $n$-bit words, $n\ge2$, let any player write a single bit from their local view.
Conditional on this bit the next speaker may be any of the three. No choice of local function
for that second speaker recovers the answer on all inputs. Thus two public bits do not suffice
when all players must
learn the answer.

## Sources

- Arora and Barak, 8 January 2007 draft, Example 12.18, p. 228, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source states complexity three and explains the upper bound. This matching lower bound for $n\ge2$, allowing the second speaker to depend on the first bit, is proved here.
