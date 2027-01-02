# Finitely generated Coxeter groups are CAT(0) groups

A Coxeter group $W$ with a finite set $S$ of simple reflections acts properly discontinuously and cocompactly by isometries on its Davis complex $\Sigma(W, S)$, with the compact chamber $K$ as a strict fundamental domain, so $W$ is a $\mathrm{CAT}(0)$ group.

**Theorem (Moussong; Davis, Lemma 5.1.7, Theorem 7.2.4 and Section 12.3).** Let $(W, S)$ be a Coxeter system with $S$ finite. Write the Davis complex as $\Sigma(W, S) = (W \times K)/{\sim}$, as in [Davis complex of a Coxeter system](davis-complex-of-a-coxeter-system.md), with the Moussong piecewise Euclidean metric, and let $W$ act on it by left translation, $u \cdot [w, x] = [uw, x]$.

1. $W$ acts on $\Sigma(W, S)$ by isometries.
2. The stabilizer of every point is a conjugate $w W_T w^{-1}$ of a spherical special subgroup $W_T$, so it is finite.
3. The image of $\{1\} \times K$, a copy of the compact chamber $K$, meets every $W$-orbit in exactly one point, and its translates cover $\Sigma(W, S)$.
4. The action is properly discontinuous: for every compact subset $C \subseteq \Sigma(W, S)$, only finitely many $u \in W$ satisfy $uC \cap C \neq \emptyset$.
5. $W$ is a $\mathrm{CAT}(0)$ group, acting geometrically on $\Sigma(W, S)$.

## Depends on

- [Davis complex of a Coxeter system](davis-complex-of-a-coxeter-system.md)
- [Coxeter matrix, Coxeter group and Coxeter system](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/coxeter-system.md)
- [Group action](../../../../GroupTheory/permutation-groups/group-actions/group-action.md)
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md)
- [Stabilizer of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)
- [Isometry](../../../../Topology/metric-spaces/isometries-of-extended-pseudometric-spaces/exact-preservation-of-extended-distances.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [CAT(0) groups](../cat-0-geometry-and-flat-torus/cat0-group-definition.md)

## Proof depends on

- [Stabilizers of points in one orbit are conjugate](../../../../GroupTheory/permutation-groups/group-actions/stabilizers-in-one-orbit-are-conjugate.md), for the stabilizer at $[w,x]$ in terms of the one at $[1,x]$.
- [Local finiteness of the Davis complex](local-finiteness-of-the-davis-complex.md)
- [Only finitely many indices meet the compact set](../../../../Topology/compactness/locally-finite-families-meeting-a-compact-set/only-finitely-many-indices-meet-the-compact-set.md), applied to the closed Coxeter cells meeting $C$.
- [Translates meeting the fundamental chamber of the Davis complex](translates-meeting-the-davis-chamber.md), for proper discontinuity after covering $C$ by finitely many chambers.
- [Moussong's theorem: the Davis complex is CAT(0)](davis-complex-is-cat0.md), for the proper $\mathrm{CAT}(0)$ metric on $\Sigma(W, S)$

## Sources

- Michael W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society Monographs 32, Princeton University Press, 2008, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691131382/the-geometry-and-topology-of-coxeter-groups), [DOI 10.1515/9781400845941](https://doi.org/10.1515/9781400845941), Chapter 5 (Section 5.1 for the action, its stabilizers and the strict fundamental domain, and Lemma 5.1.7 for properness), Chapter 7 (Theorem 7.2.4) and Chapter 12 (Section 12.3: Theorem 12.3.3 and the paragraph after it for item 5, and the proof of Theorem 12.3.4(i) for the stabilizers).
- Gabor Moussong, *Hyperbolic Coxeter Groups*, Ph.D. thesis, The Ohio State University, 1988 (not read; unverified), to which Davis credits Theorem 12.3.3.
