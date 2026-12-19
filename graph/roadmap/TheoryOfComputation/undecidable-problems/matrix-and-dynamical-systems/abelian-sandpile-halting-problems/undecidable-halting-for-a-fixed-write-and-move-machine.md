# A fixed write-and-move machine with an undecidable halting language

There exists a single deterministic machine $U$ with finite state and symbol sets, one doubly infinite tape, and one final state $H$, for which the following language of finite words is undecidable. Given a word $w$, place it starting at cell zero, with every other cell blank, and start the head at zero in the start state of $U$. The word belongs to the language exactly when $U$ reaches $H$. Each transition from a nonfinal state writes a symbol and moves one cell left or right; the machine table is fixed independently of $w$.

## Proof sketch

Michel identifies the halting language of a universal machine in this model as many-one complete for the recursively enumerable sets: every such set has a computable map to words preserving yes- and no-instances. Michel lists concrete universal machines, including Rogozhin's two-state, eighteen-symbol machine (the two states do not count the halt state). A decider for its halting language would therefore decide a recognizable undecidable set.

## Expansion

To break down the universality step, take a particular published table and its computable input encoding, and record why the simulation halts exactly on the encoded halting computations. The table, start state and final state stay the same for every input word.

## Depends on

- [Final-state halting for a write-and-move machine](write-and-move-machine-halting.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The program halting predicate is recognizable](../../../computability/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [The program halting predicate is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- P. Michel, [Small Turing machines and generalized busy beaver competition](https://doi.org/10.1016/j.tcs.2004.05.008), *Theoretical Computer Science* 326 (2004), 45–56; [author's text](https://bbchallenge.org/~pascal.michel/paperpm1.pdf), §§1.1–1.3 (halting language of a fixed machine, many-one completeness, and universal examples) and §2 (finite-word input, two-way tape, write-and-move transitions and designated halt state).
- Y. Rogozhin, [Small universal Turing machines](https://doi.org/10.1016/S0304-3975(96)00077-1), *Theoretical Computer Science* 168 (1996), 215–240, Main Theorem and §2 (universality and effective simulation).
