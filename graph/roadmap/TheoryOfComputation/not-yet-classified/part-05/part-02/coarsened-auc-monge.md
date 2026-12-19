# A four-interval identity orders optimal cuts in coarsened ranking area

Positive class weights $p_i,q_i$ have strictly increasing ratios $p_i/q_i$ on an
ordered grid. When all categories in $[l,r)$ receive one tied rank, $W(l,r)$ is the
lost pairwise area: each formerly ordered pair now receives half credit. For cutpoints
$a\le b\le c\le d$, the four-interval difference equals the total penalty on pairs
from $[a,b)$ and $[c,d)$. Consequently, given any prefix cost, every optimal last cut
for a shorter right endpoint is at most every optimal last cut for a longer endpoint.
Only nonempty last segments are considered.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The exact four-interval ranking-loss difference and the monotone ordering of optimal last cuts (each optimal last cut for a smaller right endpoint is at most each one for a larger right endpoint) are proved here.
