# Mossel–Rácz: a quantitative Gibbard–Satterthwaite theorem without neutrality

For every number $k \ge 3$ of alternatives and every social choice function, neutral or not, that is $\varepsilon$-far from the truly nonmanipulable functions, a uniformly random ranking profile is manipulable with probability at least a fixed polynomial in $\varepsilon$, $1/n$ and $1/k$.

**Theorem (Mossel and Rácz, 2015).** Let $n \ge 1$ voters and $k \ge 3$ alternatives be given, $S_k$ the set of rankings of $[k]$, and $f : S_k^n \to [k]$ a social choice function (SCF). The SCF $f$ is *manipulable at* a profile $\sigma$ if some $\sigma'$ differing from $\sigma$ only in coordinate $i$ has $f(\sigma')$ ranked above $f(\sigma)$ by $\sigma_i$; such a $\sigma$ is an *$r$-manipulation point* if moreover $\sigma'_i$ can be obtained from $\sigma_i$ by permuting at most $r$ adjacent alternatives. Let $M(f)$ and $M_r(f)$ be the sets of manipulation points and of $r$-manipulation points. For nonempty $H \subseteq [k]$ let $\mathrm{top}_H$ return the top-ranked element of $H$, and let $\mathrm{NONMANIP}(n, k)$ consist of the SCFs $\sigma \mapsto \mathrm{top}_H(\sigma_i)$ for some voter $i$ and nonempty $H$, together with the SCFs taking exactly two values $a$ and $b$ that are monotone: the outcome depends only on each voter's relative ranking of $a$ and $b$, and changing one voter's comparison from $b$ ahead of $a$ to $a$ ahead of $b$ never changes the outcome from $a$ to $b$. (A two-valued SCF whose outcome changed when a voter altered her ranking without changing her $a$–$b$ comparison would be manipulable by that voter.) With $D(f, g) = \Pr_\sigma[f(\sigma) \ne g(\sigma)]$ for uniform $\sigma \in S_k^n$ and $D(f, G) = \min_{g \in G} D(f, g)$: if $D(f, \mathrm{NONMANIP}) \ge \varepsilon$, then

$$
\Pr[\sigma \in M(f)] \ge \Pr[\sigma \in M_4(f)] \ge \frac{\varepsilon^{15}}{10^{39} \, n^{67} \, k^{166}}.
$$

Consequently, consider the random move in which a uniformly random voter takes a uniformly random block of $b = \min\{4, k\}$ consecutive positions in her ranking (one of the $k - b + 1$ blocks) and permutes the alternatives in it uniformly at random. Every profitable move at a point of $M_4(f)$ permutes at most $4$ adjacent alternatives, hence lies within some block of $b$ consecutive positions (for $k = 3$ the only block is the whole ranking, and $M_4(f) = M(f)$), so it is made with probability at least $1/(n (k - b + 1)\, b!) \ge 1/(24 n k)$. Therefore the random move is a profitable manipulation with probability at least $\varepsilon^{15} / (10^{41} n^{68} k^{167})$ for every $k \ge 3$; the source states this corollary for blocks of four, which requires $k \ge 4$, and the choice $b = \min\{4, k\}$ covers $k = 3$.

Unlike the three-alternative theorem of Friedgut, Kalai, Keller and Nisan and the neutral many-alternative theorem of Isaksson, Kindler and Mossel, no neutrality is assumed, $k$ is arbitrary, and the distance is measured from the functions that are truly nonmanipulable rather than from the larger class of functions depending on one voter or taking at most two values. For one voter ($n = 1$) the source proves separately that $D(f, \mathrm{NONMANIP}) \ge \varepsilon$ implies $\Pr[\sigma \in M_3(f)] \ge \varepsilon^3 / (10^5 k^{16})$.

## Expansion

The proof works on the graph whose vertices are ranking profiles, with an edge between profiles differing in one voter's ranking; $f$ partitions the vertices into $k$ classes, and every manipulation point lies on a boundary between two classes. A lemma of Isaksson, Kindler and Mossel gives two large boundaries, say between $f^{-1}(a)$ and $f^{-1}(b)$ in voter $1$ and between $f^{-1}(a)$ and $f^{-1}(c)$ in voter $2$; a profile on both, combined with the Gibbard–Satterthwaite theorem for the SCF of the first two voters with the others fixed, yields a nearby manipulation point. To show the two boundaries intersect substantially, profiles are grouped into fibers by the vector of pairwise preferences between $a$ and $b$ (respectively $a$ and $c$); on fibers almost contained in a boundary, a reverse hypercontractivity lemma for the correlated preference vectors gives a large intersection, and on the remaining fibers isoperimetric arguments, including the canonical path method and Lindsey's edge-isoperimetric inequality for products of complete graphs, control the boundary. A first version of the argument has bounds involving $1/k!$; refining the graph to adjacent transpositions and proving the one-voter theorem gives inverse polynomial dependence on $k$. A reduction theorem then replaces distance from functions depending on one voter or taking at most two values by distance from $\mathrm{NONMANIP}$: if $f$ is $\alpha$-close to the larger class, then either $D(f, \mathrm{NONMANIP}) < 100 n^4 k^8 \alpha^{1/3}$ or $\Pr[\sigma \in M_3(f)] \ge \alpha$.

Key unstated prerequisites needed before this node is ready for formalization:

- Ranking profiles, manipulation points and $r$-manipulation points, $\mathrm{top}_H$, monotone two-valued SCFs, and distance between SCFs under the uniform measure.
- The Gibbard–Satterthwaite theorem applied to restrictions of $f$ to two voters.
- Boundaries and fibers in the rankings graph, the reverse hypercontractivity lemma for correlated uniform bit vectors, and the edge-isoperimetric inequality for products of complete graphs.
- The one-voter quantitative theorem and the reduction theorem to distance from $\mathrm{NONMANIP}$.

## Depends on

- [Gibbard–Satterthwaite theorem](../gibbard-satterthwaite-theorem/gibbard-satterthwaite.md)

## Proof depends on

- [Gibbard–Satterthwaite theorem](../gibbard-satterthwaite-theorem/gibbard-satterthwaite.md)

## Sources

- Elchanan Mossel and Miklós Z. Rácz, "A quantitative Gibbard–Satterthwaite theorem without neutrality", Combinatorica 35(3) (2015), 317–387, [https://doi.org/10.1007/s00493-014-2979-5](https://doi.org/10.1007/s00493-014-2979-5) (main theorem; numbered locators on the next bullet).
- Elchanan Mossel and Miklós Z. Rácz, "A quantitative Gibbard–Satterthwaite theorem without neutrality", arXiv version, [https://arxiv.org/abs/1110.5888v2](https://arxiv.org/abs/1110.5888v2) (Definitions 1–5 and Theorems 1.2, 1.4 and 1.5 in Section 1; proof outline in Section 1.4; Theorem 2.2, Corollary 2.3 and Lemma 2.4 in Section 2; proofs in Sections 3–8).
