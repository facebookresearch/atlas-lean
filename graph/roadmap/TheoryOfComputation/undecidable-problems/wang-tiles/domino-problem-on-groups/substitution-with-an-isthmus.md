# The domino problem of a substitution with an isthmus is undecidable

For a black-and-white substitution of a box of $\mathbb{Z}^d$ whose black boxes carry one flexible line in one
direction and at least two disjoint ones in another, no algorithm decides the domino problem it defines.

**Substitutive colorings.** Fix a coloring $s$ of a box $\{0, \dots, k_1 - 1\} \times \cdots \times
\{0, \dots, k_d - 1\}$ of $\mathbb{Z}^d$ in black and white. Let $\lambda_0$ be a single black box at the origin
and, for $n \ge 1$, let $\lambda_n$ be the coloring of the $k_1^n \times \cdots \times k_d^n$ box obtained from
$\lambda_{n-1}$ by replacing every black box by $s$ and every white box by an all-white box of size
$k_1 \times \cdots \times k_d$. The subshift $\Lambda_s$ consists of the colorings $\tau : \mathbb{Z}^d \to
\{\circ, \bullet\}$ all of whose restrictions to finite sets agree, up to translation, with the restriction of some
$\lambda_n$ to a subset of its box.

**The $s$-domino problem.** An instance is a set of colors $B = \{\circ\} \sqcup B_\bullet$ and a tileset
$\Theta \subseteq B \times \{-1, 0, 1\}^d \times B$ containing $(\circ, \varepsilon, \circ)$ for every
$\varepsilon$, with $\pi : B \to \{\circ, \bullet\}$ sending $B_\bullet$ to $\bullet$. The answer is yes exactly
when some $\tau : \mathbb{Z}^d \to B$ other than the all-$\circ$ coloring has $\pi \circ \tau \in \Lambda_s$ and
$(\tau(x), \varepsilon, \tau(x + \varepsilon)) \in \Theta$ for all $x \in \mathbb{Z}^d$ and
$\varepsilon \in \{-1, 0, 1\}^d$; adjacency is thus enforced only along the black boxes of the substitutive
coloring.

**Isthmus.** Let $S$ be the set of coordinates of the black boxes of $s$, let $M$ be the diagonal matrix with
entries $k_1, \dots, k_d$, and let $\Phi$ be the transducer with alphabet $S$ and stateset $\{-1, 0, 1\}^d$ where
$\Phi(a, v) = (v', a')$ whenever $v + a = v' + M a'$ with $v' \in S$ and $a'$ a state, and is undefined otherwise.
Write $W$ for the set of directions corresponding to the recurrent states of $\Phi$. A *flexible line in direction
$t$* is a sequence $x_0, x_1, \dots, x_n$ with $x_j - x_{j-1} \in W$ for every $j$, whose points lie in $S$ and
whose last point is $x_n = x_0 + k_t e_t$, where $e_t$ is the $t$-th unit vector; since $S$ lies in the box, that
last point is read in the periodic extension $S + M\mathbb{Z}^d$, as the copy of $x_0$ in the neighbouring box.
Two flexible lines are *disjoint* when they share no point. The substitution $s$ has an *isthmus* if there is one
flexible line in one direction and at least two disjoint flexible lines in another.

**Theorem (Bartholdi).** Let the set $S$ of black boxes of $s$ be connected, in the adjacency used for the flexible
lines above. If $s$ contains an isthmus, then the $s$-domino problem is undecidable. The connectedness hypothesis
is the one the source supplies as Barbieri and Sablik's tacit assumption, and it is what carries the $s$-domino
problem to the Schreier graphs the proof works with.

## Proof sketch

The colorings of a substitution with an isthmus contain, densely, a possibly deformed copy of the substitution
whose graph is the [Barbieri–Sablik $H$-graph](barbieri-sablik-h-graph.md), which local rules single out as a
quasi-isometrically embedded subgraph, so that
[undecidability on that graph](domino-problem-on-the-h-graph.md) transfers.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md)
- [The domino problem is undecidable on the Barbieri–Sablik H-graph](domino-problem-on-the-h-graph.md)

## Remarks

The source's claims beyond the statement above, quoted from Section 6.3 of arXiv:2011.02735v1.

On the flexible lines: "They define then flexible lines in direction $t$ as sequences
$x_0, x_1, \dots, x_n = x_0 + (0, \dots, k_t, \dots, 0)$ in $S$ with $x_j - x_{j-1} \in W$ for all
$j = 1, \dots, n$; and say $s$ has bounded connectivity if there is at most one flexible line in each direction,
while $s$ has an isthmus if there is one flexible line in one direction, and at least two disjoint flexible lines
in another."

On the case this settles and on bounded connectivity: "They claim that if substitution $s$ has bounded
connectivity then the $s$-domino problem is decidable; and that this follows from an adaptation of their main
theorem. Their definition of bounded connectivity seems a bit too wide for this to hold; for example, the
substitution [figure] may also simulate the hyperbolic grid, yet follows their definition of 'bounded
connectivity'. What is true, and follows from their Theorem 1 and from Theorem A, is that if the transducer
$\Phi$ is bounded then the associated domino problem is decidable."

On the tacit hypothesis: "Firstly, even if this is not explicit, they assume that the collection $S$ of black
squares in $s$ is connected."

## Expansion

This page becomes ready once:

- The set $W$ of directions is pinned down. The source names it as the directions corresponding to the recurrent
  states of the transducer $\Phi$, and defines recurrence for self-similar groups rather than for states of $\Phi$;
  the definition of Barbieri and Sablik, in the next-to-last section of "The domino problem for self-similar
  structures" (not read here), settles it (source check; not yet stated).
- Where the points of a flexible line lie is settled. The source prints the whole sequence as lying "in $S$",
  which its last point $x_0 + k_t e_t$ cannot do, since $S$ lies in the box $\{0, \dots, k_1 - 1\} \times \cdots$;
  this page reads that point in the periodic extension $S + M\mathbb{Z}^d$. Barbieri and Sablik's own definition,
  not read here, settles which points the sequence may use (source check; not yet stated).
- Proposition 6.1 of the source, which carries the $s$-domino problem to the domino problem on Schreier graphs
  and which the proof uses (proof prerequisite; not yet stated).
- The local rules that single out a quasi-isometrically embedded copy of the $H$-graph inside the colorings of a
  substitution with an isthmus, which the proof uses (proof prerequisite; not yet stated).

## Sources

- L. Bartholdi, "Monadic second-order logic and the domino problem on self-similar graphs", *Groups, Geometry, and Dynamics* 16(4):1423–1459, 2022, doi:[10.4171/GGD/689](https://doi.org/10.4171/GGD/689); read in [arXiv:2011.02735v1](https://arxiv.org/abs/2011.02735v1): Theorem 1.1, stated in Section 1.4 and proved as Proposition 6.3 in Section 6.3, with the substitutive colorings, the subshift $\Lambda_s$, the $s$-domino problem and the transducer $\Phi$ of Section 6 and Section 6.1, the flexible lines, bounded connectivity and isthmus of Section 6.3 and its opening sentence that the black squares are tacitly assumed connected, and Proposition 6.1, which assumes that connectedness to carry the $s$-domino problem to the Schreier graphs.
- Sebastián Barbieri and Mathieu Sablik, "The domino problem for self-similar structures", *Pursuit of the Universal*, Lecture Notes in Computer Science 9709, Springer, 2016, pp. 205–214, doi:[10.1007/978-3-319-40189-8_21](https://doi.org/10.1007/978-3-319-40189-8_21) (the source of the substitutive domino problem and of the open case; credited by the source above, not read here).
