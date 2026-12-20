# Independent private randomness does not help on fifty blind trials

If the two observation laws coincide, a taster may use a private seed drawn before the trials
from any normalized finite probability law. Each seed chooses an entire strategy, including its
responses to later observations and feedback. The probability that all fifty replies are correct
is still exactly $1/2^{50}$; guesses need not be independent across trials.

## Sources

- Arora and Barak, 8 January 2007 draft, Example 8.4, p. 149, <https://theory.cs.princeton.edu/complexity/book.pdf>. Fifty fresh fair hidden placements are the source's protocol. Conditioning on the private random tape gives the mixed-strategy soundness.
