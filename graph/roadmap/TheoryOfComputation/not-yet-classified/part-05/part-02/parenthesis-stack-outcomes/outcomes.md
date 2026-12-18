# Balanced input, unmatched opening, and first unmatched closing have distinct outcomes

Start with just the bottom symbol. If all prefixes are safe, at time $|w|+1$ and thereafter
there is no input left. Equal final counts give an empty stack (acceptance); otherwise the
positive excess of opens remains above the bottom forever (a blank self-loop). Otherwise a
balanced prefix $p$ is followed by an unmatched close. At time $|p|+1$ and later the stack is
empty, but the close and its suffix remain unread: the machine halts without accepting.
In the stack formula the natural difference of the two counts is truncated at zero.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §3.6.1, pp. 116–117, distinguishes popping the bottom before the end, popping it on the blank, and looping there above a marker. Exact observation times are verified here.
