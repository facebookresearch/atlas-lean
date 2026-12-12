# McKelvey's yolk bound on the uncovered set

In Euclidean spatial voting under majority rule, every uncovered alternative lies within four yolk radii of the yolk center, so a small yolk confines all plausible agenda outcomes to a small region.

**Setting.** An odd number $n\ge 3$ of voters have ideal points $x_1,\dots,x_n\in\mathbb{R}^d$, $d\ge 1$, and Euclidean preferences: voter $i$ strictly prefers $y$ to $z$ iff $\|y-x_i\|<\|z-x_i\|$. Alternative $y$ beats $z$ if a strict majority strictly prefers $y$. Alternative $y$ covers $z$ if $y$ beats $z$ and every alternative that beats $y$ also beats $z$. The uncovered set $UC$ is the set of alternatives covered by no alternative. Let $\bar B(c,r)$ be a yolk.

**Theorem (McKelvey 1986).**

$$
UC\subseteq \bar B(c,4r).
$$

**Key lemma.** If $\|z-c\|>\|y-c\|+2r$ then $y$ beats $z$: every median hyperplane meets $\bar B(c,r)$, so the hyperplane bisecting $y$ and $z$ is not a median hyperplane and has a strict majority of ideal points on the side of $y$.

**Conventions.** If $r=0$ the bound gives $UC\subseteq\{c\}$, and $c$ is then the majority core point. The bound is stated for Euclidean preferences; the constant $4$ is not claimed to be sharp.

## Depends on

- [Yolk of a spatial majority game](yolk-of-spatial-majority.md)

## Proof depends on

- [Yolk of a spatial majority game](yolk-of-spatial-majority.md)

## Sources

- McKelvey, R. D. (1986). Covering, dominance, and institution-free properties of social choice. American Journal of Political Science 30, 283-314 (original source; no verified link available).
- Related record on the Banks set, which is contained in the uncovered set: [Sophisticated voting outcomes and agenda control (Banks, Social Choice and Welfare 1985)](https://doi.org/10.1007/bf00649265).
