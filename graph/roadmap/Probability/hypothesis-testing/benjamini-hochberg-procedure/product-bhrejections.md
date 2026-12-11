# Product BHRejections

The inclusive Benjamini–Hochberg rejection set at level `α`, computed **jointly** over
all `p × q` supplied pairs: reject `i` when `pv i ≤ α * k / (p*q)`, where `k` is the largest
qualifying step-up index for that one family. Selecting fewer rows before the adjustment
changes the family and may change the answer.
