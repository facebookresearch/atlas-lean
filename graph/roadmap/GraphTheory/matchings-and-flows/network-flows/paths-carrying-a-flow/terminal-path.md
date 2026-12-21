# Terminal Path

An arc-simple terminal walk (trail) starts at a vertex with no incoming arc and ends at
a vertex with no outgoing arc. No labeled arc repeats. Vertices may repeat in general;
`TerminalPath.vertices_nodup_of_rank` rules this out under a strictly increasing vertex rank.
An empty walk is allowed at an isolated vertex, which has both terminal roles.
