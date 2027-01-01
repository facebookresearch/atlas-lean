# For-program

A for-program is a program with nested loops over the positions of its input word that computes a string function; the first-order definable ones, whose Boolean variables are only ever set to true, give the first-order polyregular functions.

A *for-program* over an input alphabet $\Sigma$ and an output alphabet $\Gamma$ reads an input word $w \in \Sigma^*$ and writes an output word in $\Gamma^*$. It is built from the following constructions.

A loop binds a read-only position variable. The loop visits every position of the input once, from left to right or from right to left. Nested loops may compare their current positions, inspect the letters there and branch on those tests or on Boolean flags. No instruction other than advancing the binding loop changes a position.

A flag declared in a loop body starts false on each entry to that body. Inner loops may read and change it without resetting it. For example, a program may toggle a flag as it traverses a suffix. Each execution of `output a` appends the letter $a\in\Gamma$ to the word produced so far.

A for-program is *first-order definable* when the only update allowed for a Boolean variable is `P := true`, that is, a Boolean variable can only change from its initial value false to true.

**Variants.** A for-program can also take an input word together with distinguished positions, represented by free position variables, and produce a Boolean value taken from a distinguished Boolean variable instead of an output word.

## Remarks

Figure 1 of Bojańczyk, Kiefer and Lhote (Section 3) illustrates three uses of iteration. In (a), advance the right endpoint of a prefix and read that prefix backwards, appending each result to the previous ones (Example 3). In (b), a fresh Boolean at each position tracks the parity of the remaining suffix including the current letter. The letter is emitted just when its distance from the end is even. In (c), an occurrence of the letter $a$ between the two given positions, endpoints included, supplies a witness and sets a flag.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 3, the description of the constructions (1)–(5) and Figure 1 (the programs in Figures 1a and 1b, and the program of Figure 1c with its use of free variables and a distinguished Boolean variable), and the definition of first-order definable for-programs. The source explains the formalism on these examples and refers to M. Bojańczyk, "Polyregular functions" (arXiv:1810.08760), for a more detailed description.
