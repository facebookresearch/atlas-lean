# Similar triples have three matching angles

Let $A,B,C$ and $A',B',C'$ be ordered triples in two affine spaces, each with the metric induced by a real inner product on its translation space. Suppose the triples are similar: there is a real $r>0$ such that each pair of vertices in the first triple is at $r$ times the distance of its matching pair in the second. Then all three pairs of unoriented angles agree:

$$
\begin{aligned}
\angle ABC&=\angle A'B'C',\\
\angle BCA&=\angle B'C'A',\\
\angle CAB&=\angle C'A'B'.
\end{aligned}
$$

The vertices may be collinear or repeated. An angle with a zero-length arm is $\pi/2$.

Source: Mathlib, [`Similar.angle_eq_all`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Similarity.lean#L139 "Similar.angle_eq_all").
