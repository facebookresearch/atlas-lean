# The history language is regular

Having the shape of a halting computation is a condition a finite automaton can check.

**Lemma.** Let $\Sigma$ and $T$ be as in [computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md). Then $T$ is a regular language, so some deterministic finite automaton accepts it.

Membership in $T$ constrains the shape of a word alone. Reading the word once, an automaton checks that the separators cut it into an even number of blocks, that each block is a configuration of $Z$ written forwards or backwards according to its place, that the first block is the fixed word $q_0 a^d$ and that the last is the reversal of the fixed halting configuration. Nothing of that needs memory beyond a bounded amount.

## Depends on

- [Computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md)

## Proof depends on

None.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: the sentence that follows the definition of $T$ in Section 3, "Then $T$ is a regular language, and thus a DFA $M_T$ can be built accepting $T$".
