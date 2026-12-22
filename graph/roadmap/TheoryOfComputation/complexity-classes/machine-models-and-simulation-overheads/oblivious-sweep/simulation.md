# Exact simulator verdict, movement trace independence and visit count

For any machine and horizon the verdict agrees with the local one-sided multi-track source.
The physical trace for every other input of equal length agrees tick-for-tick, simultaneously
for input, work and output heads. There are exactly $(4T+2)(T+1)+1$ scheduled ticks. Track
count and finite alphabet are fixed for the unit packed-column cost convention.

## Sources

- Arora and Barak, 8 January 2007 joint draft, §1.2, Claim 1.9 and Remark 1.10, pp. 20–21, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives a quadratic simulation and states that head movements can be independent of the tape contents. The exact visit count here is for the packed layout and supplied horizon, not the source’s interleaved layout.
