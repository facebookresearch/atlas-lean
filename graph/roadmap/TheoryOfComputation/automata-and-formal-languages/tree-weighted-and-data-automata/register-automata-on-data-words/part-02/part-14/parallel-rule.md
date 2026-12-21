# Parallel Rule

A rule for $k$ registers and $n$ locations specifies a source, a letter, a Boolean combination
of equalities, a subset of the registers to overwrite with the input value and a destination.
The guard can compare the input, the old contents and the undefined value. The write set may be
empty, including when $k = 0$.
