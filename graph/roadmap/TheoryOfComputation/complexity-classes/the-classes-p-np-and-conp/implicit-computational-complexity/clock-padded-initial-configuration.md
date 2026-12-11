# A clock-padded initial configuration in BC±

Fix a machine with initial state $q_0$, its block code of width $L$, and a polynomial step bound $p$. There is a $\mathrm{BC}^{\pm}$ function $\operatorname{init}(n:)$ that encodes the initial configuration for $n$ with $p(|n|)$ blank cells on each side of its input word. If $w$ is that word, $B$ is the code of the blank symbol, and $h=p(|n|)$, its binary layout in tape order is

$$
B^h\,[q_0]\,0^L1^L\,[w]\,B^h.
$$

Recursion on the normal input encodes its digits, and recursion on the all-ones clock word supplies the repeated blank blocks. Padding is done before the simulation: the permutations implementing a move do not grow the tape.

## Depends on

- [Linear safe recursion: the algebras BC⁻ and BC±](linear-safe-recursion-algebras.md)
- [Block encoding of a Turing machine configuration for BC±](block-encoding-of-machine-configurations.md)
- [Polynomial clocks measured by binary input length](binary-length-polynomial-clocks.md)

## Proof depends on

None.

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Section 5.4 (pp. 215–216) and Section 5.6, “Initial configuration” (pp. 216–217), for the padding, input representation and initialization.
