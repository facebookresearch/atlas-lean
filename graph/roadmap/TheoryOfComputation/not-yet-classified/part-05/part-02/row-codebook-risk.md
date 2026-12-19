# Optimal encodings and decodings for a one-way Boolean table

Let $f$ be a Boolean table on finite row and column sets. Alice sends one symbol from a
nonempty finite alphabet $M$, and Bob predicts from that symbol and his column. With errors
counted over the entire table, a fixed decoder is optimized by assigning each row to a
nearest decoder row in Hamming distance. For a fixed encoder the minimum error equals the
sum, over messages and columns, of the smaller of the two label counts in that cell.
In particular exact prediction is possible if and only if the number of distinct rows is
at most $|M|$. Empty input sets and unoccupied message cells are allowed.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
