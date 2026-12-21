# Corners of two crossing minimum cuts

Let $V$ be finite with symmetric nonnegative
real weights on pairs of vertices. The capacity of a cut is the total weight between its two
sides. Let $S,T$ be sides of cuts of minimum capacity $\lambda$ among cuts with both sides
nonempty. Suppose the four corners $A=S\cap T$, $B=S\setminus T$, $C=T\setminus S$ and
$D=V\setminus(S\cup T)$ are all nonempty.

Each corner has cut capacity $\lambda$. The total weight between opposite corners
$(A,D)$ and $(B,C)$ is zero in each case. Between each pair of consecutive corners
$(A,B),(B,D),(D,C),(C,A)$ it is $\lambda/2$. This includes $\lambda=0$.

## Sources

- H. Nagamochi and T. Kameda, “Constructing Cactus Representation for All Minimum Cuts in an Undirected Network,” [Lemmas 3.1–3.2, pp. 139–140](https://doi.org/10.15807/jorsj.39.135), 1996. The source assumes a connected network with positive minimum cut capacity (not read; unverified). The result without that restriction is proved here.
