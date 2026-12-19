# Is Householder Run

A sequence of zero-padded Householder normals in chronological order, starting at column `k`.
Each unit (or zero) normal vanishes above its pivot. Applied to the **current** matrix, it fixes
every entry outside the trailing rectangle and sends the active subcolumn to a multiple of its
first coordinate vector. Each step, including an identity step, has both a row and a column at
index `k`; the next step acts on the updated matrix at index `k + 1`.
