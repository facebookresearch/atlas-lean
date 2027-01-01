# Recognizing the graph of a finite word substitution on two tapes

Let $m\ge 0$ be an integer, let $I=\{1,\ldots,m\}$ and let $B=\{0,1\}$. Given any list of words $h_1,\ldots,h_m\in B^*$, one can effectively construct a deterministic two-tape transducer $T_h$ with an end marker and no $\varepsilon$-transitions such that

$$
R(T_h)=\{(i_1\cdots i_k,h_{i_1}\cdots h_{i_k}):k\ge 1,\ i_1,\ldots,i_k\in I\}.
$$

Each state reads just one designated tape. Acceptance of $(w,v)$ requires consuming $w\#$ and $v\#$, where $\#$ is a fresh end marker. Indices may repeat and the words $h_i$ may be empty. The first word must be nonempty even if the second word is empty. When $m=0$ the relation is empty.

## Depends on

- [Deterministic binary transducer with an end marker](deterministic-transducers-with-an-end-marker.md)

## Proof depends on

- [Word morphisms act letter by letter](../../../automaton-minimization-and-algebraic-theory/inverse-homomorphic-images-of-regular-languages/to-list-word-morphism-of-list.md): the image of an index word is the concatenation of its letter images.

## Sources

The construction is derived here using the linked end-marker convention.
