# A connected plane graph has a realizing network with an exact dual

Let $G$ be a finite connected simple graph with vertex set $V$ that has a [crossing-free plane embedding](crossing-free-plane-embedding.md). Then there are a network $P$ with vertex set $V$ and edge set the set of edges of $G$, a finite set $F$, and a network $D$ with vertex set $F$ and the same edge set, such that $P$ [realizes](oriented-finite-network.md) $G$ and $D$ is an [exact dual](exact-dual-of-a-network.md) of $P$.

## Expansion

This node is still to be broken down. A good expansion states and links the steps of the source's proof of this theorem: a minor model of $G$ in the square-lattice graph on $\mathbb Z\times\mathbb Z$ built from the embedding (`PlaneEmbedding.exists_lattice_minor_model`); the transfer of that model to a finite rectangular grid graph (`RectangularDual.lattice_minor_in_rectangle`); the exact duality between the grid network and its dual grid network (`RectangularDual.grid_duality`); and the passage of an exact dual from a network to a graph that is a minor of its underlying graph (`Network.Duality.graphMinor`, which rests on `Network.Duality.minor` and on `Network.minor_quotient`).

## Depends on

- [Crossing-free plane embedding and planar graphs](crossing-free-plane-embedding.md)
- [Oriented finite network](oriented-finite-network.md)
- [Exact dual of a network](exact-dual-of-a-network.md)

## Sources

- [`PlaneEmbedding.exists_exact_dual`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/ExactDual.lean#L116-L123): the statement, and the four steps of its proof that the expansion lists.
- [`PlaneEmbedding.exists_lattice_minor_model`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/MinorModel.lean#L271-L276), [`RectangularDual.lattice_minor_in_rectangle`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Rectangle.lean#L303-L305), [`RectangularDual.grid_duality`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Rectangle.lean#L180), [`Network.Duality.graphMinor`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/ExactDual.lean#L96-L100) and [`Network.Duality.minor`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/CappedDuality.lean#L62-L68): the steps by name.
