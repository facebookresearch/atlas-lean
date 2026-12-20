# The accepting runs have one possible pivot and one exact clock

For any binary input $w$, an empty-stack, empty-input computation in exactly $d$ table steps
exists if and only if $w$ splits around a one into two equally long words and $d=|w|+1$.
The pivot consumes one input letter; popping the bottom costs the last, stationary step. Even
length and a central zero both rule out acceptance, including when other positions contain ones.

## Sources

- Maheshwari–Smid, 29 August 2024, §3.6.3, pp. 118–119, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source specifies the transitions and their accepted language; the exact step count is proved for that table.
