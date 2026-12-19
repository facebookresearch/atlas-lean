# Epistemic checkerboard model of a Wang tiling

Let $\lambda:\mathbb N^2\to\Gamma$ be a valid quadrant tiling by a finite set $\Gamma$ of [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) with colours in $C$. Validity means that the up colour at $(i,j)$ equals the down colour at $(i,j+1)$, and the right colour at $(i,j)$ equals the left colour at $(i+1,j)$. Use disjoint atoms for colours, the four directions $u,r,d,\ell$, and the centre labels $\heartsuit,\clubsuit,\diamondsuit,\spadesuit$; fix a centre colour $c_*\in C$.

The pointed checkerboard model of $\lambda$ has worlds $(i,j,k)$ in $\mathbb N^2\times\{u,r,d,\ell,m\}$, where $m$ marks the centre. For the square agent $s$, the equivalence classes are the five worlds at each coordinate. For the edge agent $e$, all centres form one equivalence class, and the remaining classes are the pairs $\{(i,j,r),(i+1,j,\ell)\}$ and $\{(i,j,u),(i,j+1,d)\}$, with $\ell$-worlds at $i=0$ and $d$-worlds at $j=0$ in singleton classes.

At a side world the true atoms are its direction and the corresponding colour of $\lambda(i,j)$. At a centre the true atoms are $c_*$ and its suit: $\heartsuit$ for even-even coordinates, $\clubsuit$ for odd-even, $\diamondsuit$ for odd-odd, and $\spadesuit$ for even-odd. The distinguished world is $(0,0,m)$.

## Depends on

- [Epistemic models](model.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), Definition 3.1, p. 12 (quadrant tiling), and proof of Lemma 6.3, pp. 37–38 and Figure 7 (the model).
