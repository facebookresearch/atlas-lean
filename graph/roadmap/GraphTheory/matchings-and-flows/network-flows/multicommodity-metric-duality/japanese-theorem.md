# The Japanese theorem for fractional path flows

All demands can be routed if and only
if every nonnegative length assignment has total capacity length at least the sum of the
demand-weighted shortest-path distances. Unreachable pairs have infinite distance, so even a
zero length test detects an unroutable positive demand; a zero demand contributes zero.

## Sources

- M. Iri, *On an extension of the maximum-flow minimum-cut theorem to multicommodity flows*, [introduction, p. 129, and §3, (3.4), p. 132](https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.13_03_129.pdf#page=4), credits Onaga's feasibility criterion and gives its LP proof for connected undirected networks. The extended-distance formulation for disconnected pairs is proved here.
- H. Hirai, *Multiflow Theory in Combinatorial Optimization*, [Part II, slides 34–36](https://www.kurims.kyoto-u.ac.jp/coss/coss2010/hirai.pdf#page=34), surveys this Japanese theorem.
