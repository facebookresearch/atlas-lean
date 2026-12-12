# Eight polyominoes simulating a Wang tile set

Following Ollinger's framework, Yang and Zhang turn a nonempty finite set $W$ of Wang tiles into a set $P(W)$ of eight polyominoes: a
*meat*, a single polyomino that encodes all the tiles of $W$, a *jaw*, a *filler*, three *teeth* and two *links*. However
many tiles $W$ has, $P(W)$ has eight polyominoes.

Let $W$ be a nonempty set of $n$ [Wang tiles](../wang-tiles-and-valid-tilings.md) whose edges carry $m$ different colors in total,
let $t = \lceil \log_2 m \rceil$, list the tiles of $W$ as $w_1, \dots, w_n$, and code the colors injectively by binary
words of length $t$. Polyominoes are those of [translational tilings](translational-tilings-by-finitely-many-tiles.md). A
*boundary word* lists the unit steps $u$, $d$, $l$, $r$ (up, down, left, right) along the boundary of a polyomino,
counterclockwise. Except for the teeth, each polyomino of $P(W)$ is made from a *base polyomino*, a union of $9 \times 9$
squares, by replacing some sides of length $9$ of those squares with bumps or dents; its other sides are left unchanged.

- **The meat.** Its base polyomino has, from its upper left corner, the boundary word

    $$
    d^9 \bigl(d^9r^9(d^9)^{t+1}(r^9)^2(d^9)^2(r^9)^{t+1}\bigr)^n \, u^9 r^9 \bigl((u^9)^{t+1}(l^9)^2(u^9)^2(l^9)^{t+1}u^9l^9\bigr)^n \, l^9 .
    $$

    It simulates $w_1, \dots, w_n$ in this order, from northwest to southeast. In the $i$-th repetition of the first
    bracket, the factors $(d^9)^{t+1}$ and $(r^9)^{t+1}$ are the west and south sides of the $i$-th simulated tile; in the
    $i$-th repetition of the second bracket, $(u^9)^{t+1}$ and $(l^9)^{t+1}$ are the east and north sides of the
    $(n+1-i)$-th. Each of these sides consists of $t+1$ sides of length $9$.
    - The one at the west end of a north side, at the north end of a west side, at the east end of a south side and at the
      south end of an east side carries a T-shaped bump. On a north side the bump's word $l^4ur(ul)^2d^3l^4$ replaces
      $l^9$; on a south side the bump is turned by a half turn, and on a west or east side it is the mirror image of the
      bump of a north or south side, respectively, in a line of slope $-1$.
    - The other $t$ carry the code of the color of the same edge of the Wang tile, one bit each, read from left to right on
      a horizontal side and from top to bottom on a vertical side, by dents of two kinds. On a north side a *normal dent*
      $dlul\,d^2l^2drdl^3uru\,l^2u^2ldlu$ or a *deeper dent* $d^2lul\,d^2l^2drdl^3uru\,l^2u^2ldlu^2$, one unit deeper,
      replaces $l^9$; on the other sides the dents are rotated with the side. A normal dent encodes $0$ on a north or west
      side and $1$ on a south or east side; a deeper dent encodes $1$ on a north or west side and $0$ on a south or east
      side.
- **The jaw.** Its base polyomino has, from its lower left corner, the boundary word

    $$
    \begin{aligned}
    &(r^9)^{2(n-1)(t+4)+3}u^9l^9 \bigl( u^9(l^9)^{t+1}(u^9)^2(l^9)^2(u^9)^{t+1}l^9\bigr)^{n-1} u^{18}r^{18} \bigl( d^9(r^9)^{t+1}(d^9)^2(r^9)^2(d^9)^{t+1}r^9\bigr)^{n-1} d^9r^9 (u^9)^{2(n-1)(t+4)+3}\\
    &(l^9)^{2(n-1)(t+4)+3}d^9\bigl( r^9d^9(r^9)^{t+1}(d^9)^2(r^9)^2(d^9)^{t+1}\bigr)^{n-1} l^{9}d^{9} \bigl( (l^9)^{t+1}(u^9)^2(l^9)^2(u^9)^{t+1}l^9u^9\bigr)^{n-1} l^9 (d^9)^{2(n-1)(t+4)+3},
    \end{aligned}
    $$

    read as one word. On the sides drawn in orange in Figures 4 and 5 of the source it carries T-shaped dents, which
    match the T-shaped bumps of the meat, and deeper dents of the same shape as those of the meat.
- **The filler.** Its base polyomino has, from its upper left corner, the boundary word

    $$
    d^{18} r^9 (d^9)^{t+1} r^{18} d^{18} (r^9)^{t+1} u^9 r^9 (u^9)^{t+1} l^{18} u^{18} (l^9)^{t+1} u^9 l^{18},
    $$

    and its bumps are those drawn in Figure 6 of the source. Its base polyomino and its bumps match exactly a portion
    inside the jaw and the dents there: the fillers fill the larger holes that the meats leave inside the jaws.
- **The teeth.** Three polyominoes that do not depend on $W$, each smaller than a $9 \times 9$ square, drawn in Figure 7
  of the source. The first fills the gap between a normal dent and a deeper dent, vertically or horizontally, the second
  the gap between two vertical deeper dents, and the third the gap between two horizontal deeper dents.
- **The links.** The base polyomino of the horizontal link is the rectangle of width $18(n-1)(t+4)+9$ and height $9$, with
  boundary word $d^9(r^9)^{2(n-1)(t+4)+1}u^9(l^9)^{2(n-1)(t+4)+1}$. Bumps matching the shapes of the normal dent and of the
  deeper dent are added to its left and right sides, respectively (Figure 8 of the source). The vertical link is the
  horizontal link rotated by $\pi/2$.

The jaw, the filler and the links depend only on $n$ and $t$, and the teeth on neither; the meat also depends on the order
of the tiles and on the codes of their colors.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Proof depends on

None.

## Sources

- C. Yang, Z. Zhang, "Translational tiling with 8 polyominoes is undecidable", *Discrete & Computational Geometry*
  75(4):1048–1059, 2026, doi:[10.1007/s00454-024-00706-1](https://doi.org/10.1007/s00454-024-00706-1). Numbering of the
  version read, arXiv:2403.13472v1 (titled "A proof of Ollinger's conjecture: undecidability of tiling the plane with a
  set of 8 polyominoes"): the proof of Theorem 3 in Section 2, with the general boundary words of the meat, the jaw, the
  filler and the horizontal link, the words of the T-shaped bump and of the two dents, the color encoding, and Figures 3
  (the meat), 4 and 5 (the jaw), 6 (a filler), 7 (the teeth) and 8 (the links). The positions and orientations of the
  meat's T-shaped bumps are read from Figure 3. The filler's word printed in the version read has $r^{18}r^{18}$ in
  place of $r^{18}d^{18}$; the printed word does not close up, and the word above is the boundary of the base polyomino
  drawn in Figure 6. The source describes the framework of N. Ollinger, "Tiling the plane with a fixed number of
  polyominoes", *LATA 2009*, Lecture Notes in Computer Science 5457, pp. 638–647,
  doi:[10.1007/978-3-642-00982-2_54](https://doi.org/10.1007/978-3-642-00982-2_54), as using eleven polyominoes in
  these roles: a meat, a jaw, a filler, four teeth and four links.
