# Depth–size tradeoff for parity

On $n\ge1$ bits, both odd and even parity require
exactly $2^{n-1}$ terms in a smallest DNF and exactly $2^{n-1}$ clauses in a smallest CNF.
These depth-two sizes count terms or clauses, not the output connective or input literals.

At each fixed depth $d\ge2$, both functions have unbounded fan-in AND/OR circuits of depth
at most $d$ and size $2^{O(n^{1/(d-1)})}$. Conversely, for some $\varepsilon_d>0$ and all
sufficiently large $n$, no such circuit of size at most $2^{\varepsilon_d n^{1/(d-1)}}$
computes odd parity. Here variables and their negations are available as inputs for free;
size counts operation gates. In particular, parity does not belong to $\mathsf{AC}^0$.

## Sources

- R. Williams, *CS294-152: Lower Bounds*, MIT (2018), lecture notes on restricted circuit lower bounds, <https://people.csail.mit.edu/rrw/cs294-2018/ac0-switching-lemma.txt>: the depth-two theorem, the all-depth upper bound and Håstad's lower bound.
