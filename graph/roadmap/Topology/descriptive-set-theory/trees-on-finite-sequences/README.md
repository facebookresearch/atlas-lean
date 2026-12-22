# Trees on finite sequences

For a type $A$, a tree on $A$ is a set $T$ of finite sequences of elements of $A$ that is closed under deleting the last entry: whenever a sequence $x$ followed by one more entry $a$ lies in $T$, the sequence $x$ lies in $T$. Trees on $A$ form a complete sublattice of the lattice of sets of finite sequences.

## Idea

Removing last entries repeatedly gives every initial segment, so a tree is closed under taking prefixes. Its infinite branches are the infinite sequences all of whose initial segments lie in it; closed subsets of sequence spaces arise this way.

## Statements

- [Trees as prefix-closed sets of finite sequences (`Descriptive.tree`)](trees-as-prefix-closed-sets-of-finite-sequences.md)
- [The subtree at a node (`Descriptive.Tree.subAt`)](the-subtree-at-a-node.md): Serves the main definition: it regards a node of a tree as a new root.
