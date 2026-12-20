# Monotonicity of ball radius derivatives under analytic expansion

Let $m\ge 2$ and $N\ge 1$. Let $c(t)=(c_i(t))_{i=1}^N$ be a real-analytic motion of centers in $\mathbb R^m$ on $0\le t\le 1$. Assume the centers are pairwise distinct throughout the motion and every distance $\|c_i(t)-c_j(t)\|$ is nondecreasing in $t$. Fix positive, time-independent base radii $r_i$. Let $U_m(t;s)$ and $I_m(t;s)$ be the union and common-intersection volumes with the common squared-radius increment $s>0$.

For every fixed $s>0$, both radius partial derivatives exist throughout the motion, and $t\mapsto\partial_s U_m(t;s)$ is nondecreasing while $t\mapsto\partial_s I_m(t;s)$ is nonincreasing. These are comparisons of the radius derivatives, not of the time derivatives.

## Depends on

- [Ball volumes with a common squared-radius increment](ball-volumes-with-common-squared-radius-increment.md).

## Proof depends on

- [Regularity under common squared-radius variation](regularity-under-squared-radius-variation.md), for continuity of the radius partials and the fixed cells at each time.
- [Time variation of a moving-ball union](time-variation-of-moving-ball-volumes.md) and [time variation of a moving-ball intersection](time-variation-of-moving-ball-intersection.md), with the wall convention and hypotheses stated on each page.
- [Interchanging partials of moving-ball volumes](interchanging-partials-of-moving-ball-volumes.md), on the region of joint analyticity only.
- [Nesting of truncated power walls](nesting-of-truncated-power-walls.md), for both closed-cell inclusions in Bezdek–Connelly’s Lemma 2, and [monotonicity of measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md), for the corresponding wall measures.
- [Mixed time and radius partials of the moving-ball volumes](mixed-radius-time-partials-of-ball-volumes.md).
- [The sign of the mixed partials for an expanding motion](radius-derivatives-monotone-in-time-on-the-analytic-region.md).

## Expansion

Take the two mixed partials and their sign from the pages above, which assume that every nonempty closed nearest-point power cell (for the union) or farthest-point power cell (for the intersection) has nonempty interior. Record the cases that hypothesis excludes: a closed nearest-point or farthest-point power cell with empty interior that persists during a motion, where the closed walls of the source's Lemma 6 can count lower-dimensional cells. Record the source's passage to a fixed radius: for a nearby radius parameter $s_0$ the $t$-derivative of the radius partials exists with the appropriate sign except at finitely many times (a statement for each such $s_0$, unlike the finitely many radii at a fixed time in the definition of the set $U$), the radius partials are continuous in $t$ at $s_0$, and a continuous function with nonnegative derivative except at finitely many points is monotone.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §6, pp. 228–230, Lemma 5, the definition of $U$ and the conclusion and proof of Lemma 6, in the pairwise-distinct case. [arXiv:math/0108098v1](https://arxiv.org/pdf/math/0108098v1), §§5–6, pp. 7–8, has the same numbering for Theorem 2 and Lemmas 5–6; the statement and argument here follow the journal version.
