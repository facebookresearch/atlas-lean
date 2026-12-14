# Alternating squaring of atom-labelled trees

Fix an integer $k \ge 1$. The *$k$-alternating square* takes a finite ordered rooted tree whose nodes carry atoms and whose root-to-leaf paths all have length $k$. It interleaves two root-to-leaf traversals of that same tree to make a tree of height $2k$.

Write $r$ for the input root. The output root records $(r,r)$. At an output node recording an ordered pair $(p,q)$, the label is the atom at $p$ followed by the atom at $q$. For each child $p'$ of $p$, in the given order, the node has a child recording $(q,p')$. Thus the second coordinate of each child is the node that just advanced; the first coordinate is carried over from the other traversal. An output path alternates advances along the two input paths, and after $2k$ steps the output leaves correspond to all ordered pairs of input leaves, including diagonal pairs.

Viewed as a word function, the input tree is encoded by prefix labels and brackets around the ordered list of children of each internal node. The output uses the same encoding with the two atoms of a node written consecutively. Input words not encoding a balanced atom-labelled tree of height $k$ give the empty word. Atom labels need not be distinct in the definition of the function.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Bojańczyk, “On the growth rates of polyregular functions”, LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), Section 3.1.2, the alternating square tree diagram and word encoding in the proof of Lemma 3.5, and the origin-pair diagram in the proof of Lemma 3.6.
