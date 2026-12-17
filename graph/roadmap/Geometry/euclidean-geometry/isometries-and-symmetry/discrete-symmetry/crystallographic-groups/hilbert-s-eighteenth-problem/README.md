# Hilbert's eighteenth problem: crystallographic groups and tilings of space

Let $E$ be a finite-dimensional real inner product space. There is a finite family of crystallographic groups of isometries of $E$ such that every crystallographic group of isometries of $E$ is conjugate to a group of the family by an invertible affine map of $E$. Here a group of isometries of $E$ is [crystallographic](../is-crystallographic.md) when it is discrete and some compact set meets every orbit; equivalently, when it is discrete and [the vectors of its translations span $E$](../translation-lattices/is-crystallographic-iff.md). So in each dimension there are only finitely many crystallographic groups up to affine equivalence. This is Bieberbach's third theorem (1910–1912).

Hilbert asked three questions (Problem 18, pp. 466–467). The first is the one above: whether in $n$-dimensional Euclidean space there are only finitely many essentially different groups of motions with a fundamental region, as was known for the plane and for space. The second is whether there are polyhedra that are not fundamental regions of any group of motions and whose congruent copies nevertheless fill space; the answer is yes. The third is how to arrange equal solids of a given form, such as spheres or regular tetrahedra, most densely in space; for spheres the answer is the [Kepler conjecture](../../../../../discrete-geometry/packings-and-coverings/euclidean-sphere-packings/kepler-conjecture/kepler-conjecture.md), proved by Hales, and for other solids the question has no general answer.

## Idea

A wallpaper pattern repeats in two independent directions, and its symmetries form a group of motions of the plane with a bounded fundamental region. There are exactly [$17$ such groups](../wallpaper-and-space-groups/there-are-17-wallpaper-groups.md), and in space the crystallographers had found [$230$](../wallpaper-and-space-groups/space-groups.md), or $219$ when mirror images are not distinguished. Hilbert saw in this a general property of Euclidean space, in contrast with the hyperbolic plane, where there are infinitely many kinds.

Bieberbach's answer has three steps, known as his three theorems. First, the translations of a crystallographic group form [a subgroup of finite index](../translation-lattices/finite-index-translation-subgroup.md), and their vectors form [a lattice of full rank](../translation-lattices/is-zlattice.md); so the group is built from a lattice and a finite group of orthogonal maps that preserves it. Second, [every isomorphism between two crystallographic groups is induced by an affine map](../affine-rigidity/exists-affine-equiv-apply-eq.md), so two such groups that are isomorphic as groups are affinely equivalent. Third, there are only finitely many crystallographic groups up to isomorphism: up to a linear change of coordinates only finitely many pairs of a lattice and a finite group preserving it occur, and each pair gives only finitely many groups.

For the second question Reinhardt gave a polyhedron in 1928, and Heesch a polygon in 1935, whose congruent copies tile, while in no tiling by them does the symmetry group of the tiling act transitively on the tiles; such a tile is not a fundamental region of any group of motions.

## Statements

- [Bieberbach's third theorem](exists-finite-family-affine-equiv-conj.md): the affine form, which answers the first question
- [Bieberbach's third theorem](exists-finite-family-mul-equiv.md): the form up to isomorphism of groups, from which the affine form follows
- [A polyhedron that tiles space and is not a fundamental domain](polyhedron-that-tiles-space-and-is-no-fundamental-domain.md): the answer to the second question

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 18, pp. 466–467. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- L. Bieberbach, *Über die Bewegungsgruppen der Euklidischen Räume*, Math. Ann. 70 (1911), 297–336, and *(Zweite Abhandlung.) Die Gruppen mit einem endlichen Fundamentalbereich*, Math. Ann. 72 (1912), 400–412 (read in the scans of the volumes).
- K. Reinhardt, *Zur Zerlegung der euklidischen Räume in kongruente Polytope*, Sitzungsber. Preuss. Akad. Wiss. Berlin (1928), 150–155.
- H. Heesch, *Aufbau der Ebene aus kongruenten Bereichen*, Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. I, N. F. 1 (1935), 115–117.
- T. C. Hales, *A proof of the Kepler conjecture*, Ann. of Math. 162 (2005), 1065–1185, and T. Hales et al., *A formal proof of the Kepler conjecture*, Forum Math. Pi 5 (2017), e2.
- J. Milnor, *Hilbert's problem 18: on crystallographic groups, fundamental domains, and on sphere packing*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 491–506.
