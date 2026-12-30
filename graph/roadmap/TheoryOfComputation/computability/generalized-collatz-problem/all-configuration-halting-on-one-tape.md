# Uniform halting from every configuration of a single-tape machine

In the model of Endrullis, Grabmayer and Hendriks (Definition 2.3), a deterministic Turing machine has finitely many states and a single two-way infinite tape over $\{0,1\}$, with $0$ blank. The transition table is a partial function of the state and the scanned symbol. A defined transition writes a symbol, moves the head one cell left or right and specifies the next state.

A configuration specifies **any** state, the head position and a tape with only finitely many nonblank cells. It need not be reachable from an input. The machine halts from that configuration if, after finitely many steps (possibly zero), the table has no entry for the current state and scanned symbol.

Endrullis, Grabmayer and Hendriks recall Herman's theorem (Theorem 2.4) for this binary tape model: the set of machines that halt from every configuration is $\Pi^0_2$-complete under computable many-one reductions. Machines are given by effective codes of their finite transition tables.

## Depends on

- [One step of a single-tape Turing machine](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/step-some.md): the general write and move convention for defined transitions.
- [Halting from a configuration](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-from.md): the general termination convention, here with an undefined table entry as the stopping condition.
- [The arithmetical class $\Pi_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md): the class $\Pi^0_2$ and the pairing convention.
- [The emptiness index set](../../degrees-and-hierarchies/arithmetical-hierarchy/emptiness-index-set-is-pi01-complete.md): the definitions of many-one reduction and completeness.

## Proof depends on

- [Bounded search from arbitrary counter configurations](bounded-search-from-arbitrary-counter-configurations.md)
- [Binary tape simulation preserving halting from every configuration](binary-tape-simulation-from-every-configuration.md)
- [$\Sigma_1$ is the class of recursively enumerable predicates](../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md): the recursively enumerable predicates in the definition of $\Pi^0_2$.
- [R.e. predicates are recognizable by single-tape machines](../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/of-re-pred.md): a recognizer with halting as acceptance.
- [Binary codes of natural numbers in a tape alphabet are primitive recursive](../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/primrec-map-encode-nat.md): the recognizer's input word.
- [The code of the initial configuration is primitive recursive](../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/primrec-to-coded-cfg-init-cfg.md): initialization on a word.
- [The coded step is primitive recursive](../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/primrec-coded-step.md): the step function on codes.
- [The coded step commutes with coding](../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/coded-step-to-coded-cfg.md): agreement with actual runs.
- [One step of a counter machine](../../equivalence-of-models/counter-machines/counter-step.md): increment, truncated decrement and the zero test.

## Expansion

Compare the finite-support and stopping conventions with Definition 2.3 and Theorem 2.4.
Check the effective coding of the composite reduction, including immediate halting and
arbitrary auxiliary states.

## Sources

For Herman's uniform halting theorem, as recalled in Theorem 2.4:

- J. Endrullis, C. Grabmayer and D. Hendriks, "Complexity of Fractran and productivity", in *Automated Deduction – CADE-22*, Lecture Notes in Computer Science 5663, Springer, 2009, pp. 371–387, doi:10.1007/978-3-642-02959-2_28; read as arXiv:0903.4366v3, <https://arxiv.org/abs/0903.4366v3>: Theorem 2.2 (uniform halting of Fractran programs is $\Pi^0_2$-complete), Theorem 2.4 (uniform halting of Turing machines) and the translation of Turing machines into Fractran programs in Section 2, in the numbering of that version.
