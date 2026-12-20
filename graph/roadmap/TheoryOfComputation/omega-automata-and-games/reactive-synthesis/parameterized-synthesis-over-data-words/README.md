# Parameterized synthesis over data words

The population is finite in each execution, but its size is not fixed by the specification. System must choose a strategy for one population that works against every fair environment behavior on it.

- [Executions with system, environment and shared processes](process-executions.md)
- [First-order logic on process executions](first-order-execution-logic.md)
- [Parameterized synthesis and winning populations](winning-populations-and-synthesis.md)
- [Halting instances in the two-counter reductions](two-counter-halting-instances.md)

## Two variables with order and successor

For two reusable variables, same-process equivalence, order and successor, Bérard, Bollig, Lehaut and Sznajder state undecidability when all processes are shared (Theorem 5). Their proof route adapts Figueira and Praveen’s two-counter encoding for games of repeating values to asynchronous moves. This is a synthesis result: the corresponding satisfiability problem, with system-only processes, is decidable (Table 1, citing Bojańczyk and coauthors).

- [The two-variable reduction from counter-machine halting](two-variable-counter-encoding.md)

## Full first-order logic without order

For each order-free sentence, truth depends only on bounded counts of actions on each process and on counts of the processes of each type and profile. This leads to a vector game in which tokens represent processes.

- [Locality steps for counting process classes](locality-steps-for-process-classes.md)
- [A counting normal form for order-free process sentences](process-counting-normal-form.md)
- [Parameterized vector games on bounded action counts](parameterized-vector-games.md)
- [Order-free sentences for vector-game acceptance conditions](vector-acceptance-sentence.md)
- [Strategy correspondence between order-free synthesis and vector games](strategy-correspondence.md)

Theorem 17 states undecidability for both the vector game and order-free synthesis when all processes are shared. The proof goes from two-counter halting to the game, then **from games to sentences**. By contrast, Corollary 16 gives decidability for order-free synthesis with arbitrarily many system-only processes when the numbers of environment-only and shared processes are fixed.

- [The all-shared vector-game reduction from counter-machine halting](shared-vector-game-counter-encoding.md)
- [Transferring all-shared game hardness to order-free synthesis](shared-order-free-synthesis-transfer.md)

## Sources

- B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, [Parameterized Synthesis for Fragments of First-Order Logic over Data Words](https://doi.org/10.1007/978-3-030-45231-5_6), FoSSaCS 2020, LNCS 12077, pp. 97–118, §§2–5, Table 1, Theorems 5, 6 and 17, Lemma 11 and Corollary 16; [full version with proofs](https://arxiv.org/abs/1910.14294v1), Appendices A–C and E.
- M. Bojańczyk, C. David, A. Muscholl, T. Schwentick and L. Segoufin, “Two-variable logic on data words”, *ACM Transactions on Computational Logic* 12(4), article 27, 2011 (the satisfiability result cited in Table 1).
