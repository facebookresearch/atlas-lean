# Opposite rounding reports identify the underlying mass and both local error flows

Index adjacent even and odd bins by $j\ge0$. One instrument may round an odd report
down by one; the other may round it up by one. Neither moves even values. Given the
two observed nonnegative tables $(l_e,l_o)$ and $(r_e,r_o)$, let $P_j$ be their total
mass difference on completed pairs before $j$, and $D_j=P_j+l_e(j)-r_e(j)$.
A nonnegative explanation exists exactly if $0\le P_j\le r_e(j)$ and $0\le D_j$
everywhere. The true even and odd masses and both moved amounts are unique, including
at empty odd bins. Probability tables and finite histograms may be padded with zeros.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The exact compatibility and recovery conditions for opposite rounding of odd bins are proved here.
