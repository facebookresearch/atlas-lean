# The tile set of a Turing machine with an end marker is computable from the machine

**Coding of lists.** Let $\langle\cdot,\cdot\rangle:\mathbb N^2\to\mathbb N$ be the [pairing function](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md). Code finite lists of natural numbers as on the page on [oracle-computable matrices](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/oracle-matrix.md): the empty list has the code $0$, and putting $a$ in front of a list with the code $c$ gives a list with the code $1+\langle a,c\rangle$. This is a bijection between the finite lists and $\mathbb N$.

**Coding of machines.** Consider the Turing machines $M=\langle\Sigma,Q,q_0,q_1,\delta\rangle$ of the page [Halting reduces to tiling with an eventually constant left column](halting-reduces-to-tiling-with-an-eventually-constant-left-column.md) with $\Sigma=\{0,\dots,\sigma-1\}$ and $Q=\{0,\dots,\kappa-1\}$. The code of $M$ is the code of the list that begins with $\sigma,\kappa,\square,\#,q_0,q_1$ and continues, for all $(q,s)\in Q\times\Sigma$ in lexicographic order, with the three numbers $q',s',\Delta$ of the instruction $\delta:qs\mapsto q's'\Delta$, where $0,1,2$ stand for $L,S,R$.

**Coding of tile sets.** Code the colours $s\in\Sigma$, $qs$, $\otimes$, $*$ and $**$ by $\langle0,s\rangle$, $\langle1,\langle q,s\rangle\rangle$, $\langle2,0\rangle$, $\langle2,1\rangle$ and $\langle2,2\rangle$, and in general take natural numbers as colours. The code of a tile type $t$ is $\langle\langle L(t),R(t)\rangle,\langle U(t),D(t)\rangle\rangle$. A code of a finite tile set with the distinguished tile types $t_0\ne t_1$ is the code of a list of the codes of its tile types, without repetition, that begins with $t_0$ and $t_1$.

**Statement.**

1. The codings are effective in both directions: the code is computed from the numbers that describe a machine or a tile set by a primitive recursive function; it is decidable whether a natural number is the code of a machine, or of a tile set; and the numbers that describe the machine or the tile set are computed from the code by primitive recursive functions.
2. There is a primitive recursive function that maps the code of every such machine $M$ to a code of its tile set $T_M$ with the distinguished tile types $t_0$ and $t_1=t_{q_1\#}$.

## Depends on

- [Halting reduces to tiling with an eventually constant left column](halting-reduces-to-tiling-with-an-eventually-constant-left-column.md), for the machines and the tile set $T_M$
- [Tiling with a fixed origin and an eventually constant left column](tiling-with-a-fixed-origin-and-an-eventually-constant-left-column.md)
- [Oracle-computable Boolean matrices](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/oracle-matrix.md), for the coding of lists
- [The pairing function is computable](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md)

## Proof depends on

- [The first projection of the pairing function is computable](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-unpair-fst.md)
- [The second projection of the pairing function is computable](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-unpair-snd.md)

## Expansion

Look for the closure properties of the primitive recursive functions on codes of lists in a textbook on computability and cite them with an exact locator.

## Sources

- R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter I (not read; unverified): background, for primitive recursive codings of finite sequences.
- The codings, the statement and its proof are derived here.
