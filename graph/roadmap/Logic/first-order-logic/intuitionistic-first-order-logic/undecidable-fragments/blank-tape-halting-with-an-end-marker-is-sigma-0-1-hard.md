# Halting on the blank tape is $\Sigma^0_1$-hard for Turing machines with an end marker

Consider the Turing machines $M=\langle\Sigma,Q,q_0,q_1,\delta\rangle$ with the end marker $\#$ of the page [Halting reduces to tiling with an eventually constant left column](halting-reduces-to-tiling-with-an-eventually-constant-left-column.md), with letters and states numbered from $0$, and their codes, which are effective in both directions, as on the page [The tile set of a Turing machine with an end marker is computable from the machine](tile-set-of-a-turing-machine-is-computable.md). For every set $A\subseteq\mathbb N$ in [$\Sigma^0_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md) there is a computable function that maps every $n\in\mathbb N$ to the code of such a machine $M_n$ with

$$
n\in A\quad\Longleftrightarrow\quad M_n\text{ halts on the blank tape},
$$

and if $M_n$ halts, it halts while it scans the cell that holds $\#$.

## Depends on

- [Halting reduces to tiling with an eventually constant left column](halting-reduces-to-tiling-with-an-eventually-constant-left-column.md), for the machines and for halting on the blank tape
- [The tile set of a Turing machine with an end marker is computable from the machine](tile-set-of-a-turing-machine-is-computable.md), for the codes of the machines
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Σ₁ is the class of recursively enumerable predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Parametrized s-m-n theorem](../../../../TheoryOfComputation/computability/exists-computable-code.md)
- [Compiling partial recursive codes to blank-tape machines with a nonrecurring start state](../../../modal-logic/epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/arbitrary-arrow-update-logic-undecidability/blank-tape-halting-reduction.md)
- [Folding a two-way infinite tape onto a tape with an end marker](folding-a-two-way-tape-onto-a-tape-with-an-end-marker.md)

## Expansion

Look for the statement in a textbook on computability and cite it with an exact locator.

## Sources

- R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter I (not read; unverified): background, for the completeness of the halting problem among the recursively enumerable sets.
- The statement for these machines and its proof are derived here.
