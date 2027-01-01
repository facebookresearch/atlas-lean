# Vertex classes of polygon corners

Let $S$ be a [paired-side quotient](paired-side-quotient.md) that is a connected surface without boundary, with face maps $q_i:P_i\to S$. List the corners of each subdivided face once in cyclic order as $p_{i,1},\ldots,p_{i,r_i}$, without repeating the first one at the end. The set of corner occurrences is

$$
K=\{(i,j):i\text{ is a face index},\ 1\le j\le r_i,\ j\in\mathbb Z\}.
$$

Define the corner map $\nu:K\to S$ by $\nu(i,j)=q_i(p_{i,j})$. The vertex set is $\nu(K)$ and the corner class of a vertex $v$ is the fiber $C(v)=\nu^{-1}(\{v\})$. Two different indices of one face that map to $v$ give two terms in a sum over $C(v)$, whereas the two sides meeting at a single corner do not give two occurrences of it.

## Depends on

- [A polyhedral surface from paired polygon sides](paired-side-quotient.md)

## Expansion

Check the source for the treatment of straight subdivision corners in the vertex classes and in angle sums.

## Sources

- I. Pak, *Lectures on Discrete and Polyhedral Geometry*.
