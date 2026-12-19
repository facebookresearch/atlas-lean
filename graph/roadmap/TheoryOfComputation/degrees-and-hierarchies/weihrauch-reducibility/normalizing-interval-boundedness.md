# Restricting interval boundedness to the open unit interval

Let $\mathrm B_I$ choose a point between two real endpoints given by a left name of the lower endpoint and a right name of the upper one. Requiring both endpoints to belong to $(0,1)$ gives the strongly Weihrauch equivalent problem $\mathrm B'_I$:

$$
\mathrm B_I\equiv_{sW}\mathrm B'_I.
$$

## Proof sketch

Brattka and Gherardi use the increasing bijection $h:(0,1)\to\mathbb R$, $h(t)=\tan(\pi t-\pi/2)$. Both $h$ and its inverse are computable on ordinary names, on left names and on right names. Transport the two endpoints by the same map, and transport a point chosen between their images back by the inverse map. The latter step uses only the chosen point.

## Depends on

- [Interval boundedness from one-sided names](interval-boundedness.md)
- [Weihrauch reducibility](weihrauch-reducibility-of-problems.md)

## Proof depends on

None.

## Sources

- V. Brattka and G. Gherardi, [*Effective choice and boundedness principles in computable analysis*](https://doi.org/10.2178/bsl/1294186663), *Bulletin of Symbolic Logic* 17 (2011), 73–117. [arXiv:0905.4685v4](https://arxiv.org/abs/0905.4685v4): Lemma 3.5 and its proof (p. 14).
