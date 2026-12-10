# Facial corners in a rotation scheme

A rotation scheme records the cyclic order of edge ends at each vertex, measured using a local orientation, together with a sign for each edge recording whether the local orientations at its endpoints agree when followed along the edge. In tracing a face boundary, an edge side is followed to a vertex, where the walk continues through the corner between consecutive edge ends. At an edge whose sign reverses the local orientations, the side switches in the rotation projection. A cyclic ordering with just one edge end has a corner from that end back to itself.

## Depends on

- [Graph embeddings in the plane and projective plane](graph-embeddings-in-the-two-planes.md)
- [Face size in a graph embedding](face-size-in-a-graph-embedding.md)

## Proof depends on

This is the local rule for tracing a face, not an assertion that distinct corners in the same face have distinct vertices.

## Sources

- M. N. Ellingham, “Construction Techniques for Graph Embeddings,” in *2014 PhD Summer School in Discrete Mathematics*, University of Primorska Press, Famnit Lectures 3 (2014), [viewer page 18](https://www.hippocampus.si/ISBN/978-961-6832-93-9/files/basic-html/page18.html), “Rotation schemes” and “Face tracing for rotation projections.”
