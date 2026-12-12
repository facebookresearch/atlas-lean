# Fitting a short closed path into a hemisphere

A length bound can put an entire loop on one side of a plane through the centre of the unit sphere. The useful points to compare are halfway apart **along the loop**, not necessarily farthest apart on its trace. Choosing these two points also gives a disc bound in the plane.

## Expansion

- If a continuous closed spherical traversal has length $L<2\pi$, choose $p,q$ dividing the traversal into two arcs of length $L/2$. They are not antipodes. Every point $x$ of the traversal satisfies $(p+q)\cdot x>0$, so $(p+q)/\|p+q\|$ is a pole of an open hemisphere containing it. Indeed $d(p,x)+d(x,q)\le L/2<\pi$ for the angular distance. The great circle shows why the bound must be strict.
- There exists a simple spherical loop containing no antipodal pair but lying in no open hemisphere. For example, normalise $(\cos t,\sin t,\tfrac12+\cos(3t))$ to unit length for $t$ modulo $2\pi$. Opposite longitudes have heights before normalisation summing to one; the loop takes both signs of height and is invariant under rotation by a third of a turn. Averaging any strictly positive supporting linear functional over these rotations would give a strictly positive vertical one, which is impossible.
- A Jordan curve separating the unit sphere into two regions of equal spherical area has length at least $2\pi$. If it lay in an open hemisphere, one of its two sides would contain the opposite closed hemisphere and also an open set beyond it.
- In the Euclidean plane a closed path of finite length $L$ lies in the closed disc of radius $L/4$ centred at the midpoint of any pair bisecting its arclength: $2\|x-(p+q)/2\|\le\|x-p\|+\|x-q\|\le L/2$. In particular length at most four suffices for a unit disc, whereas diameter at most two alone does not, as the vertices of an equilateral triangle of side two show.

## Depends on

- [Following a great circle past its shortest arc](great-circle-motion.md)
- [Function of bounded variation on a set](../../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §2H, Lemma 2.23 and Exercises 2.24–2.26, pp. 25–26; solutions and examples, p. 188.
