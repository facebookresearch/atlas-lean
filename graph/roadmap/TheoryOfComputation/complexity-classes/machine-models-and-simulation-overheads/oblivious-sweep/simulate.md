# Run the fixed-horizon sweeping decision simulator and record all three head movements

With horizon $T$, preload $T+1$ input cells (read blank after end) while laying out the packed
input and work tracks, then sweep back. Each of $T$ simulated transitions uses four local passes:
gather symbols, write and propagate left marks, propagate right marks, and return. Finite track
operations at a visited column cost one tick; a decision is emitted at the stationary output
head in one final tick. Absence of a verdict by the horizon is reported as none. The supplied
window and pass count are scheduling parameters, not a constructed time-bound clock.

## Sources

- Arora–Barak, joint 8 January 2007 web draft, §1.2, Claim 1.9 and Remark 1.10, pp. 20–21, <https://theory.cs.princeton.edu/complexity/book.pdf>. These are packed tracks, not the book's interleaved layout or its $5kT^2$ count.
