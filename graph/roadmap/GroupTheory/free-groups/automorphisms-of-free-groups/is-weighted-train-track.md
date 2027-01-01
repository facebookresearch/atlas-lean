# Weighted train-track condition

In a graph representative of an automorphism, give
all edges nonnegative real weights $w$, the same in both directions. The weight of a path
is the sum of its edge weights with multiplicities. For a real factor $t$ and a set $L$ of
edges, require that the image of each $x$ in $L$ uses only edges in $L$ and weighs $t w(x)$.
For every direction $d$ of positive weight in $L$, the image of $d$ must have a first edge
$D(d)$ of positive weight, preceded by a prefix $P(d)$ of weight zero. The image of a reverse
direction is the reverse path with orientations reversed.

In each edge image from $L$, take every pair $a,b$ of successive positive-weight directions
with intervening word $u$ of weight zero. Starting with the reverse of $a$, the free group
element of $u$, and $b$, iterate the following rule on triples, where $f_*$ denotes edge
substitution in the free group and prefixes stand for their group elements:

$$(d,g,e) ↦ (D(d), P(d)^{-1} f_*(g) P(e), D(e)).$$

No iterate, including the initial triple, may be of the form $(d,1,d)$. The condition alone
allows $L$ empty or all weights zero.

See also M. Bestvina and M. Handel, Train tracks and automorphisms of free groups, Ann. of Math. 135
(1992).
