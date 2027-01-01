# The top gap of a reversed path is the original bottom gap

Let $n\ge 1$ be an integer and $s=(s_0,\ldots,s_n)$ a real path with
$s_0=0$. Set $r_j=s_n-s_{n-j}$ for $0\le j\le n$. For either path $u$,
write $M_{1,n}(u)\ge\cdots\ge M_{n+1,n}(u)$ for its positions in
descending order, counting repeated values with multiplicity.

The top gap of $r$ equals the bottom gap of $s$ for every such path.

$$
M_{1,n}(r)-M_{2,n}(r)=M_{n,n}(s)-M_{n+1,n}(s).
$$

## Depends on

- [Order statistics and gaps of a one-dimensional random walk](order-statistics-and-gaps-of-random-walks.md)

## Proof depends on

None.

## Expansion

Check the correspondence between descending ranks under reversal, retaining
all occurrences of a value. Check the two-position case $n=1$ separately.
For a repeated minimum verify that both sides vanish.

## Sources

The result is derived here using the linked convention for descending ranks
and gaps.
