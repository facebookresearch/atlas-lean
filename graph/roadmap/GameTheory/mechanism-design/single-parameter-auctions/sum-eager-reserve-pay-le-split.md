# Receipt split

With nonnegative reserves `r` and values `t`, the eager receipt is at most
`∑ i, (if r i ≤ t i then r i else 0) + ∑ i, ∑ j ≠ i, min (t i) (t j)`: the sum of the reserves of
all bidders that clear them, plus the sum of pairwise minima over ordered pairs of distinct
bidders. (In the proof, the first sum dominates the winner's reserve and the second the Vickrey
price of the surviving bids.)
