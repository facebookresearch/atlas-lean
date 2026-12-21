# Hyperarithmetical sets of natural numbers

Fix [Kleene's ordinal notations](kleene-ordinal-notations.md) and their
[jump hierarchy](jump-hierarchy-along-kleene-notations.md). A set
$A\subseteq\mathbb N$ is **hyperarithmetical** if there is some $a\in O$
for which $A\le_T H_a$: a single oracle computation with oracle $H_a$
decides membership in $A$ on every input. Write $\mathrm{HYP}$ for the class
of such sets. The witness is a valid notation, not an arbitrary countable
ordinal or a single oracle that works for the entire class.

## Depends on

- [Kleene's system of ordinal notations](kleene-ordinal-notations.md)
- [Jump hierarchy along Kleene notations](jump-hierarchy-along-kleene-notations.md)
- [Turing reducibility of predicates](../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-reducible-pred.md)

## Sources

- W. Dean and A. Naibo, *Recursive Functions*, Stanford Encyclopedia of Philosophy, [Spring 2025 archive, §3.6.2](https://plato.stanford.edu/archives/spr2025/entries/recursive-functions/#AnalHier), the informal characterization of HYP preceding Theorem 3.15.
- R. Weisshaar, *Some Results in Computability Theory*, University of Notre Dame doctoral dissertation (2019), [version 1](https://doi.org/10.7274/pr76f19199j), §1.2.2, the definition of hyperarithmetical reducibility with the empty oracle.
