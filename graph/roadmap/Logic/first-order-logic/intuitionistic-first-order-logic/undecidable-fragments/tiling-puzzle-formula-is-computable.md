# The formula of a deterministic tiling puzzle is computable from the puzzle

Take tiles to be natural numbers, so that a [deterministic tiling puzzle](deterministic-tiling-puzzle.md) $G = \langle T, R, E, \mathit{ok}\rangle$ is given by a list of its tiles, the table of $R$ and the tiles $E$ and $\mathit{ok}$. Let puzzles given in this way be coded by natural numbers through a coding $G \mapsto \langle G \rangle$ computable in both directions: the code of a puzzle is computable from the puzzle, and from a number one can compute whether it codes a puzzle and, if it does, the puzzle. Let formulas be coded by natural numbers through a coding $\varphi \mapsto \ulcorner \varphi \urcorner$ computable in both directions in the same sense. List the environment $\Gamma_G$ of the [formula of $G$](delta-2-formula-of-a-tiling-puzzle.md) with the formulas (1)–(5) first, in this order, followed by the formulas (0) in the lexicographic order of the quadruples $(K, L, M, N)$ of tiles, and let $\Phi_G$ be the resulting formula. Then there are computable functions $F, \overline F : \mathbb N \to \mathbb N$ such that, for every puzzle $G$,

$$
F(\langle G \rangle) = \ulcorner \Phi_G \urcorner \qquad \text{and} \qquad \overline F(\langle G \rangle) = \ulcorner \overline{\Phi_G} \urcorner,
$$

where $\overline{\Phi_G}$ is the [monadic translation](monadic-translation-of-easy-formulas.md) of $\Phi_G$.

## Depends on

- [Deterministic tiling puzzles](deterministic-tiling-puzzle.md)
- [The Δ₂ formula of a deterministic tiling puzzle](delta-2-formula-of-a-tiling-puzzle.md)
- [Easy formulas and their monadic translation](monadic-translation-of-easy-formulas.md)

## Proof depends on

Dependencies not recorded.

## Expansion

A good expansion adds and links the pages that a proof of the computability of $G \mapsto \Phi_G$ and $G \mapsto \overline{\Phi_G}$ needs. The read source calls the reduction effective (proof of Theorem 4.5, p. 13) and gives no proof of its computability.

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; read as arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: the proof of Theorem 4.5, which calls the reduction of puzzles to formulas effective (p. 13), and Theorem 4.9 with the remark before it (p. 14), of arXiv:1610.02675v3. The source fixes no coding of puzzles or of formulas; the codings and the listing of $\Gamma_G$ are assumptions of this page.
