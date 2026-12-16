# Round

A completed round on `G`. While an edge remains, choose a vertex `a` of least positive
`arcDegree D` in the current graph and any current neighbor `b`. Delete all edges incident to
`a` or `b` before the next pick. Ties are unrestricted. Each pick requires a finite vertex type;
the round stops exactly when the graph has no edges.
