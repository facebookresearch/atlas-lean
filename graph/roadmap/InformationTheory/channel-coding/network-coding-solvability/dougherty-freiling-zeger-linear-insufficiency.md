# Dougherty–Freiling–Zeger insufficiency of linear network coding

There is a network that is solvable by network coding over an alphabet of size four but has no linear solution over any finite field, no vector-linear solution, and no linear solution over any nontrivial module over a finite commutative ring.

**Theorem (Dougherty–Freiling–Zeger, 2005).** A network coding problem consists of a finite directed acyclic graph, source messages over a common finite alphabet $\mathcal{A}$ with $\lvert \mathcal{A} \rvert \ge 2$, edges each carrying one alphabet symbol, and receivers each demanding a specified subset of messages; it is solvable over $\mathcal{A}$ if there are edge and decoding functions meeting all demands for all message values. A solution is *linear over an $R$-module* $G$ (with $R$ a finite commutative ring with identity and $G$ a nonzero finite $R$-module, used as alphabet) if every edge function and every decoding function is an $R$-linear map $G^m \to G$ of its inputs; *linear over $\mathbb{F}_q$* and *vector-linear over $\mathbb{F}_q^k$* are the cases $G = R = \mathbb{F}_q$ and $R = \mathbb{F}_q$, $G = \mathbb{F}_q^k$. There is a network coding problem $\mathcal{N}$ such that:

1. $\mathcal{N}$ is solvable over an alphabet of size $4$, by a nonlinear code;
2. $\mathcal{N}$ has no linear solution over any finite field;
3. $\mathcal{N}$ has no vector-linear solution over any finite field and any dimension $k \ge 1$, and no linear solution over any nonzero finite module over any finite commutative ring.

## Expansion

The network is built from two component networks: one whose linear solvability forces characteristic $2$ behaviour (related to the Fano matroid) and one whose linear solvability forces characteristic different from $2$ (related to the non-Fano matroid). Dougherty, Freiling and Zeger show that a linear solution over a module would induce, on each component, linear relations whose coefficients cannot simultaneously satisfy both characteristic conditions, which yields items 2 and 3. Item 1 is an explicit nonlinear solution over a four-letter alphabet given by the edge functions written in the paper; it is not obtained by running the two component solutions coordinatewise.

Key unstated prerequisites needed before this node is ready for formalization:

- Linear network codes over finite fields, vector spaces and modules over finite commutative rings.
- The two component networks and the characteristic constraints that their linear solutions impose.
- Verification of the explicit nonlinear solution over a four-letter alphabet.

## Depends on

- [Linear code](../../error-correcting-codes/linear-codes/linear-code.md)

## Proof depends on

- [Linear code](../../error-correcting-codes/linear-codes/linear-code.md)

## Sources

- R. Dougherty, C. Freiling and K. Zeger, "Insufficiency of linear coding in network information flow", *IEEE Transactions on Information Theory* 51(8) (2005), 2745–2759, [doi:10.1109/TIT.2005.851744](https://doi.org/10.1109/TIT.2005.851744) (the main theorem stated in the abstract, with the network constructions and linear-solvability analysis of Sections II–III and the nonlinear solution).
