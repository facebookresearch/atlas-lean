# Distance Graph

The simple graph on `V` in which two distinct vertices `u` and `w` are adjacent when some port
joins them, that is, `(G.graph.rot (u, j)).1 = w` or `(G.graph.rot (w, j)).1 = u` for some port
`j`; loops and parallel ports are forgotten. Its graph distance defines the radius-`t`
neighbourhoods.
