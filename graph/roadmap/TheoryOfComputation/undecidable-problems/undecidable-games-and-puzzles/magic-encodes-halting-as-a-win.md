# A forced Magic position encodes halting as an Alice win

Given a Turing machine and its input, Churchill, Biderman and Herrick construct a reachable two-player Magic position in which all remaining moves are forced. Alice wins if the machine halts on that input. If it does not halt, play continues in an unbreakable deterministic loop and the game is a draw, not a win for Bob. The construction uses standard-size tournament-legal decks and relies on neither hidden information nor chance once the position is set up.

**Proof sketch (Churchill, Biderman and Herrick, §§3–5).** Initialize the tape of Rogozhin's fixed two-state, eighteen-symbol universal machine with the computation to be simulated. Section 5.2 and Table 3 describe how a suitable opening draw of a 60-card Legacy deck lets Alice set up the board, including the tape tokens, the two controller phases and the order of her spells. The choices that set up the computation precede the forced play. Each nonhalting instruction is carried out by a cycle of spells.

The halt instruction is symbol 17 in state A. When its Rhino token dies, the active Rotlung Reanimator creates an untapped blue Assassin. Illusory Gains gives it to Alice. Blue was the only creature color she lacked, and Prismatic Omen makes her land every basic land type. Because the token was untapped, Coalition Victory is not skipped: on her third turn of the cycle Alice casts it and wins. If the halt instruction never occurs, the forced simulation continues; the paper applies rule 104.4b to this case.

## Depends on

- [Forced-play outcomes in Magic](magic-forced-play-outcomes.md)
- [Single-tape machines and simulation of a machine on its input](../../turing-machines/universal-machines/small-universal-turing-and-register-machines/state-symbol-complexity-of-universal-turing-machines.md)

## Proof depends on

- [Rogozhin's small universal Turing machines (the two-state, eighteen-symbol case)](../../turing-machines/universal-machines/small-universal-turing-and-register-machines/rogozhin-small-universal-turing-machines.md)
- [One forced cycle simulates one nonhalting instruction](magic-simulates-a-machine-step.md)

## Sources

- A. Churchill, S. Biderman and A. Herrick, [“Magic: The Gathering Is Turing Complete”](https://doi.org/10.4230/LIPIcs.FUN.2021.9), *FUN 2021*, LIPIcs 157 (2020), article 9, abstract, §§2.1, 4.1–4.6, 5.2 and Appendix B, Tables 1–3.
- Y. Rogozhin, [“Small universal Turing machines”](https://doi.org/10.1016/S0304-3975(96)00077-1), *Theoretical Computer Science* 168 (1996), 215–240 (the machine used in the construction).
