# Color deficiency of a Wang tile set

The color deficiency of a finite Wang tile set is the number of tiles minus the largest number of edge colors used in any one direction.

Let $T$ be a finite set of [Wang tiles](wang-tiles-and-valid-tilings.md). For $d \in \{N, E, S, W\}$, let
$C_d(T) = \{t_d : t \in T\}$ be the set of colors occurring on side $d$. Write $n(T) = |T|$ and

$$
c(T) = \max_{d \in \{N, E, S, W\}} |C_d(T)|.
$$

The *color deficiency* of $T$ is

$$
\delta(T) = n(T) - c(T).
$$

Each $C_d(T)$ is an image of $T$, so $c(T) \le n(T)$ and $\delta(T) \ge 0$. Jeandel and Rolin call
$\delta(T)$ the *parameter* $n-c$; later work also calls the same quantity color deficiency.

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Sources

- E. Jeandel and N. Rolin, "Fixed Parameter Undecidability for Wang Tilesets", in E. Formenti (ed.), *Proceedings AUTOMATA and JAC 2012*, Electronic Proceedings in Theoretical Computer Science 90, 2012, pp. 69–85, doi:[10.4204/EPTCS.90.6](https://doi.org/10.4204/EPTCS.90.6); Section 1.3, first three paragraphs (pp. 71–72 in the proceedings; numbering of arXiv:1208.2769v1).
