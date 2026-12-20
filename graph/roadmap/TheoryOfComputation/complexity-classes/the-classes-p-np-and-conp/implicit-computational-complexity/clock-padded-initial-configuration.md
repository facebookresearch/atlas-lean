# Block layout of a padded initial configuration

Fix the machine's initial state $q_0$ and a block code of width $L$. Let $w$ be the input's binary word, $B$ the block for a blank cell, and $h$ the number of blank cells supplied on each side. The word representing the initial configuration, read in tape order, is

$$
B^h\,[q_0]\,0^L1^L\,[w]\,B^h.
$$

Here $[w]$ means the symbol blocks for the digits of $w$, concatenated in their original order. For example, for the one-digit input $1$, this part of the word is the chosen block $[1]$ itself. The empty input contributes no symbol block. The parameter $h$ describes the finite tape window being encoded; the layout alone does not say how large that window must be to run a particular transition procedure.

## Depends on

- [Block encoding of a Turing machine configuration for BC±](block-encoding-of-machine-configurations.md)

## Proof depends on

None.

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Section 5.4 (pp. 215–216) for the order of blocks and Section 5.6 (pp. 216–217) for the blank cells supplied on each side of the input.
