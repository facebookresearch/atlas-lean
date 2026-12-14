# Phase

One phase of recompression from `s` to `t`: cut prefixes and suffixes and compress blocks, take
the alphabet `Γ` of the resulting equation, then twice choose $L \subseteq \Gamma$, pop with the
partition $(L, \Gamma \setminus L)$ and compress every pair of $L \times (\Gamma \setminus L)$. Both
partitions use the alphabet computed after block compression.
