# Timed removal of one position with a binary countdown

At each visited position, one
counted zero test of the counter; if it is not zero, decrement it (`decTimed`) and move on. The
theorems below describe a canonical counter of value `k < |w|`; for a larger value the walk ends
at the end of the list and removes nothing.
