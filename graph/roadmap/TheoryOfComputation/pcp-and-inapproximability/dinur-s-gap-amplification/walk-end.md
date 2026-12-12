# Endpoint of a port walk

`walkEnd G t u w` is the vertex reached from `u` by following the
outgoing ports `w 0, …, w (t - 1)`: `walkEnd G 0 u w = u` and
`walkEnd G (t + 1) u w = walkEnd G t (G.graph.rot (u, w 0)).1 (fun i => w i.succ)`.
