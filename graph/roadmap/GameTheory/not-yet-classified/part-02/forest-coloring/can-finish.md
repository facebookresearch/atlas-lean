# Forced proper completion in the alternating coloring game

Let $G$ be a simple graph on a vertex type with decidable equality. Given natural numbers
$h,k$ and a partial assignment $b$ from $k$ colors, Alice has at most $h$ moves counting both
players to reach a full proper coloring. A blank vertex
with no available color loses immediately for Alice. A turn assigns a legal color to one blank;
Alice chooses on her turn (`true`) and must succeed against every Bob choice on his (`false`).
Neither player may pass.

## Sources

- Dunn, Larsen, Lindke, Retter and Toci, [arXiv:1410.5223v1](https://arxiv.org/abs/1410.5223v1), 20 October 2014, §1, p. 1; the bounded play predicate is used here.
