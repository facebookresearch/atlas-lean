# Progressive and nonprogressive contagion are equivalent

Let $G$ be a locally finite
simple graph and $q \le 1$. Some finite set is contagious under the best-response dynamics if and
only if some finite set is contagious under the progressive dynamics.

Here each vertex chooses between an old and a new behavior, and adopting the new one is a best
response at a vertex $v$ exactly when $q \deg(v)$ is at most the number of neighbors of $v$ that
have adopted it. Under the best-response dynamics $h_q$ every vertex updates to its best response
in each round; under the progressive dynamics $\bar h_q(S) = S \cup h_q(S)$ adopters also keep
the new behavior. A set of initial adopters is contagious when every vertex eventually adopts the
new behavior permanently.

## Sources

- derived here, for Theorem 2.1 of Jon Kleinberg, "Cascading Behavior in Networks: Algorithmic and Economic Issues", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 24, pp. 613–632 (not read); numbering of the author's version posted on J. Kleinberg's page at Cornell University (the version read): §2, Theorem 2.1 (p. 4), which is stated there for countably infinite, locally finite graphs and $0 < q < 1$.
- derived here, for Lemma 2 of Stephen Morris, "Contagion", *Review of Economic Studies* 67(1) (2000), 57–78, as posted on the MIT Department of Economics' site (the version read): Appendix, Lemma 2 (p. 75), the equivalence of its conditions [3] and [4], whose condition [4] asks the best-response rounds from a finite set to increase to all vertices, a stronger form of contagion under the best-response dynamics, and which is stated there for connected, countably infinite graphs with bounded degree.
