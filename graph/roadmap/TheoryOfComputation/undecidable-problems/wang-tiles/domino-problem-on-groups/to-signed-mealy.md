# To Signed Mealy

Extend the transducer to signed input and output letters, with `true` for positive and
`false` for inverse. From state $q$, reading $s$ moves to its successor and emits the output at
$(q,s)$. Reading $s^{-1}$ moves to the unique predecessor $q'$ under the transition for $s$ and
emits the inverse of the output at $(q',s)$. The initial state is unchanged.

## Sources

- [N. Aubrun and N. Bitar, *Domino Snake Problems on Groups* (arXiv:2307.12655v1, §5, Definition 7) (not read; unverified)](<https://arxiv.org/abs/2307.12655v1>).
