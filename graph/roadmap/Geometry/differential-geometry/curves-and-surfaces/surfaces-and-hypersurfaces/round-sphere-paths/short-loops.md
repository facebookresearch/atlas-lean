# Fitting a short closed path into a hemisphere

A length bound can put an entire loop on one side of a plane through the centre of the unit sphere. The useful points to compare are halfway apart **along the loop**, not necessarily farthest apart on its trace. Choosing these two points also gives a disc bound in the plane.

## Expansion

- For arclength-bisecting endpoints $p,q$ of a closed spherical traversal of length $L<2\pi$, the pointwise estimate is $d(p,x)+d(x,q)\le L/2<\pi$ for each point $x$ of the trace, where $d(u,v)=\arccos(u\cdot v)$. Apply the path-length bound to the two pieces of a half-traversal at a visit to $x$. This estimate gives $(p+q)\cdot x>0$. A great circle traversed once has length $2\pi$ and contains antipodal points, so the hemisphere bound is strict.
- An explicit simple loop with no antipodal pair and no containing open hemisphere is obtained by normalizing $(\cos t,\sin t,\tfrac12+\cos(3t))$ to unit length for $t$ modulo $2\pi$. The longitude determines the parameter, and the unnormalized heights at opposite longitudes sum to one, ruling out antipodal pairs. The loop has heights of both signs and is invariant under rotation by $2\pi/3$ around the vertical axis. Averaging a strictly positive supporting linear functional over the three rotations would give a vertical linear functional still strictly positive on the loop, which is impossible. Exercise 2.24 gives a different, pictorial construction.
- For the equal-area argument, a Jordan curve in an open hemisphere leaves the opposite closed hemisphere in a single complementary component. That component is open and also contains a nonempty open set on the curve's side of the equator, so its area is strictly greater than $2\pi$.
- For a continuous closed plane path of finite length $L$, choose any pair of parameter visits dividing the traversal into halves of length $L/2$, with images $p,q$. Every point $x$ of the trace satisfies $2\|x-(p+q)/2\|\le\|x-p\|+\|x-q\|\le L/2$. Thus the closed disc of radius $L/4$ centered at $(p+q)/2$ contains the trace, and $L\le4$ guarantees containment in a unit disc. Diameter at most two alone does not suffice: the three vertices of an equilateral triangle of side two have diameter two but require a disc of radius at least $2/\sqrt{3}>1$.

## Depends on

- [Following a great circle past its shortest arc](great-circle-motion.md)
- [Function of bounded variation on a set](../../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)

## Proof depends on

- [Accumulated length is continuous](accumulated-length-continuity.md)
- [Spherical path length bounds the angle between its endpoints](spherical-path-length-bounds-angle.md)
- [Arclength bisection determines a hemisphere containing a short loop](arclength-bisection-hemisphere.md)
- [A spherical Jordan curve dividing the area equally has length at least two pi](equal-area-spherical-loop-length.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §2H, Lemma 2.23 and Exercises 2.24–2.26, pp. 25–26; solutions and examples, p. 188.
