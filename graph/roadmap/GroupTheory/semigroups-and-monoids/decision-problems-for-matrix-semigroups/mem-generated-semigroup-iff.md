# Mem generated Semigroup iff

Membership is equivalent to evaluation of a word with a first index `i` and a list of
remaining indices `is`. The fold starts at `A i` and right-multiplies by each remaining matrix
in list order, so the empty tail represents a singleton word, not the identity matrix.
