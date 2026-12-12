# Is Blob

A **blob** of `G` (Allman–Baños–Mitchell–Rhodes 2023, Definition 7): a subgraph `H` of `G`
that is connected, contains no cut edge (`Graph.IsBridge`) of `G`, and is maximal for the
subgraph order with these two properties. The blobs of `G` are the components of `G` without its
cut edges (`Graph.isBlob_iff`).
