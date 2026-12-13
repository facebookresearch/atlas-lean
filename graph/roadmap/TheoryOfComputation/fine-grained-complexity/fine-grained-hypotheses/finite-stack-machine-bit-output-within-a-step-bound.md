# Bit output of a finite-stack machine within a step bound

A *finite-stack machine with bit input and output* is a machine as on [Finite-alphabet TM2 with binary input and output](../../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md), without its polynomial time bound: Mathlib's `Turing.FinTM2` with every stack alphabet finite and bijections between the input and output stack alphabets and the two bits (`Turing.TM2ComputableAux Bool Bool`).

For words $x$ and $y$ over the bits and $t \in \mathbb N$, the machine *outputs $y$ on input $x$ within $t$ steps* when, started from the configuration with the main label, the initial internal state, $x$ on the input stack and every other stack empty, it reaches after some number $s \le t$ of steps the halted configuration whose internal state is the initial one, whose output stack holds exactly $y$ and whose other stacks are all empty. A word is placed on a stack by replacing each bit with its symbol under the bijection of that stack, the first bit on top. The input stack and the output stack may be the same stack. This is Mathlib's `Turing.TM2OutputsInTime`, applied to the words translated by the two bijections.

## Depends on

- [Finite-alphabet TM2 with binary input and output](../../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)

## Proof depends on

None.

## Sources

- Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, file `Mathlib/Computability/TuringMachine/Computable.lean`: `FinTM2` ([lines 43–70](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/Computable.lean#L43-L70)), its step function ([lines 100–103](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/Computable.lean#L100-L103)), `initList`, `haltList` and `TM2OutputsInTime` ([lines 109–132](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/Computable.lean#L109-L132)) and `TM2ComputableAux` ([lines 140–148](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/Computable.lean#L140-L148)); file `Mathlib/Computability/TuringMachine/StackTuringMachine.lean`: statements, configurations and the step of the TM2 model ([lines 125–171](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/StackTuringMachine.lean#L125-L171)); file `Mathlib/Computability/StateTransition.lean`: `EvalsTo` and `EvalsToInTime` ([lines 254–268](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/StateTransition.lean#L254-L268)).
- Anthropic, `formal-math` repository at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, file `eth/MainResults.lean`: the description of the machine ([lines 23–35](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/MainResults.lean#L23-L35)) and its use in `DecidesKSat` and `CountsWithin` ([lines 89–95](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/MainResults.lean#L89-L95), [lines 156–160](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/MainResults.lean#L156-L160)).
