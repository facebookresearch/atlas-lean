# Turing-machine acceptance on a given word is undecidable

Let $M$ be a deterministic single-tape Turing machine with an unbounded tape and distinct accepting and rejecting states, and let $w$ be an input word for $M$. Write $\langle M\rangle$ for a finite description of $M$ and $\langle M,w\rangle$ for a standard effective binary encoding of the description and the word. The machine *accepts* $w$ if its run on $w$ reaches the accepting state. Both reaching the rejecting state and running forever count as not accepting.

**Theorem.** The language

$$
A_{\mathrm{TM}}=\{\langle M,w\rangle : M\text{ accepts }w\}
$$

is undecidable. There is no Turing machine that halts on every input string, accepts every string in $A_{\mathrm{TM}}$, and rejects all other strings. In particular, the input to this decision problem includes both the machine description and the word; the machine is not fixed in advance.

## Proof idea

Suppose a decider $H$ existed. Construct a machine $D$ that, on a machine description $\langle M\rangle$, runs $H$ on $\langle M,\langle M\rangle\rangle$ and reverses its answer. On input $\langle D\rangle$, it then accepts exactly when it does not accept. The contradiction rules out $H$.

## Depends on

- [Decision problems](../../complexity-classes/the-classes-p-np-and-conp/decision-problem.md)

## Proof depends on

None.

## Sources

- M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage Learning, 2013, §3.1, Definitions 3.3 and 3.6 (Turing machine and decider); §4.2, Theorem 4.11, p. 202, and its diagonal proof on pp. 207–208.
