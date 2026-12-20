# The standard model of Buss's language

In the standard interpretation of [Buss's language](buss-language.md) on the natural numbers, $0$, successor, addition, multiplication and order have their usual meanings. Halving rounds down. For natural numbers $x,y$, binary length and smash are given by

$$
|x|=\lceil\log_2(x+1)\rceil,\qquad x\#y=2^{|x|\cdot|y|}.
$$

In particular the length of zero is zero.

## Sources

Source: `CSLibExt.Logics.FirstOrder.BoundedArithmetic`, `Cslib.Logic.FOL.BoundedArithmetic.instNat`.

- Olaf Beyersdorff, [*On the correspondence between arithmetic theories and propositional proof systems – a survey*](https://eprints.whiterose.ac.uk/id/eprint/74440/), *Mathematical Logic Quarterly* 55(2), 2009, §5 (pre-review numbering) (not read; unverified).
