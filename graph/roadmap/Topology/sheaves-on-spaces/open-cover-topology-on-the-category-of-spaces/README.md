# Open-cover topology on the category of spaces

On the category of topological spaces, consider the families of continuous maps $f_i:U_i\to X$ into a fixed space $X$ in which every $f_i$ is an open embedding and the images of the $f_i$ together cover $X$. These families form a precoverage, and the Grothendieck topology it generates is the open-cover topology on the category of spaces.

## Idea

This turns all spaces at once into one site: a space is covered by open pieces of itself, possibly given abstractly as other spaces embedded openly. Each representable presheaf is a sheaf for this topology, so continuous maps glue along open covers.

## Statements

- [The Grothendieck topology of jointly surjective open embeddings (`TopCat.grothendieckTopology`)](the-grothendieck-topology-of-jointly-surjective.md)
- [Jointly surjective families of open embeddings (`TopCat.precoverage`)](jointly-surjective-families-of-open-embeddings.md): Serves the main statement: it is the precoverage that generates the topology.

## In Mathlib

- [Every representable presheaf on the category of spaces is a sheaf for this topology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/TopCat/GrothendieckTopology.lean#L87 "TopCat.subcanonical_grothendieckTopology")
