# Horizontal and vertical line piercing of closed rectangles

Let $\mathcal R$ be a finite family of closed axis-parallel rectangles. Finite sets $X,Y\subseteq\mathbb R$ specify the vertical lines $x=s$ for $s\in X$ and the horizontal lines $y=t$ for $t\in Y$. They **pierce** $\mathcal R$ if each $R\in\mathcal R$ meets at least one selected line, that is, if

$$
X\cap I_x(R)\ne\varnothing \quad\text{or}\quad Y\cap I_y(R)\ne\varnothing
$$

for every $R$. The number of lines is $|X|+|Y|$: a horizontal and a vertical line count separately even when their coordinate values agree. The **line piercing number** $\lambda(\mathcal R)$ is the least such total. For the empty family it is zero. Contact with the boundary counts; the line need not cross the interior.

## Depends on

- [Projection intervals of a closed axis-parallel rectangle](rectangle-projection-intervals.md).

## Proof depends on

None; this is a definition.

## Sources

- V. Vatter, [*An Erdős–Hajnal analogue for permutation classes*](https://doi.org/10.46298/dmtcs.1328), pp. 3–4, Figure 2 and the paragraph before Corollary 4: projection transversals may contain endpoints, whereas slicing there requires meeting the interior.
