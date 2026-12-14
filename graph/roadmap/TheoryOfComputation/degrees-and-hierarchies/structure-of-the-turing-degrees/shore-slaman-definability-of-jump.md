# Shore–Slaman definability of the Turing jump

The Turing jump operator is definable in the first-order language of the partial order of all Turing degrees.

**Theorem (Shore and Slaman, 1999).** Let $\mathcal{D} = (D, \le)$ be the partial order of all Turing degrees. There is a first-order formula $\psi(x, y)$ in the language $\{\le\}$ such that for all degrees $\mathbf{a}, \mathbf{b}$, $\mathcal{D} \models \psi(\mathbf{a}, \mathbf{b})$ if and only if $\mathbf{b} = \mathbf{a}'$.

## Expansion

The proof combines Slaman–Woodin coding of countable relations by degree parameters with Kumar's join theorem (a forcing argument showing that above every degree $\mathbf{a}$ that is not arithmetic-in-a-suitable-sense there are degrees $\mathbf{g}$ with $\mathbf{g} \vee \mathbf{a}$ controlled), to show that $\mathbf{a}'$ is the least degree $\mathbf{b}$ such that a definable family of codes for models of arithmetic computable from degrees in the interval behaves correctly. The key technical step is a forcing construction showing that the jump is characterized by which degrees join up to it.

Key unstated prerequisites needed before this node is ready for formalization:

- Slaman–Woodin coding of relations by degree parameters
- Kumar forcing and the join theorem for Turing degrees
- Definability of arithmetical relations in $\mathcal{D}$ with parameters

## Depends on

- [The Turing jump](../turing-degrees-and-the-turing-jump/jump.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Rigidity of the full Turing-degree order](../turing-degrees-and-the-turing-jump/rigidity-of-the-turing-degrees.md)

## Proof depends on

- [The Turing jump](../turing-degrees-and-the-turing-jump/jump.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Rigidity of the full Turing-degree order](../turing-degrees-and-the-turing-jump/rigidity-of-the-turing-degrees.md)

## Sources

- R. A. Shore and T. A. Slaman, "Defining the Turing jump", *Mathematical Research Letters* 6 (1999), 711–722, [https://doi.org/10.4310/MRL.1999.v6.n6.a10](https://doi.org/10.4310/MRL.1999.v6.n6.a10) (main theorem).
