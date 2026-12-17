# Every relevant bit of a small sign junta has detectable stable influence

Let a sign rule depend only on $k$ specified bits. At correlation $0\le r\le1$, define
stable influence at $i$ by weighting its squared Walsh coefficients at sets containing
$i$ by $r^{|S|-1}$. If changing $i$ changes any output, this influence is at least
$(r/2)^{k-1}$; if not, it is zero. In particular a nonconstant rule has a coordinate
achieving the bound. Unused positions are allowed in the specified set.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 6.3, p. 163, which asks for one coordinate of a nonconstant k-junta with stable influence at least ((1−δ)/2)^(k−1)/k. The stronger bound without the divisor k on every relevant bit and the zero-influence assertion for the remaining bits are proved here.
