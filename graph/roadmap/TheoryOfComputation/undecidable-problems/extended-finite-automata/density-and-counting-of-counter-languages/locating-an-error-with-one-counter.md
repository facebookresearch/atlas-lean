# Locating a faulty step with one counter

A machine told in advance where the error sits checks it with one counter and three reversals.

**Lemma.** Let $\Sigma$, $T$ and $L_{na}(p)$ be as in [computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md), and let $\%$ be a letter outside $\Sigma$. The language

$$
\bigcup_{p \ge 1} \%^p L_{na}(p)
$$

lies in $\mathrm{DCM}(1, 3)$: some deterministic one-way counter machine whose single counter reverses at most three times accepts it, in the notation of [reversal-bounded counter machines](reversal-bounded-counter-machines.md).

Such a machine reads the block $\%^p$ and adds $p$ to its counter, then decrements the counter by one for each further letter read and checks that the head stands inside the block carrying some $ID_i$, at position $j$ of $ID_i$, when the counter reaches zero. It moves right to the separator that closes that block, incrementing the counter, so that the counter holds the distance from the $p$-th letter to the end of the block; it then decrements the counter while moving along the block that carries $ID_{i+1}$, which is written in the direction opposite to the block of $ID_i$, so that the counter reaches zero at the letter of $ID_{i+1}$ that matches position $j$ of $ID_i$, up to the one letter by which a step of $Z$ may lengthen or shorten a configuration. There it inspects the five letters around that position, the two states and the letter following each of them, and accepts when they imply that $ID_{i+1}$ is not the configuration $Z$ reaches from $ID_i$ in one step. A finite-state check run alongside confirms that the input after $\%^p$ lies in $T$. The counter goes up, down, up and down, which is three reversals.

## Depends on

- [Computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md)
- [Reversal-bounded counter machines](reversal-bounded-counter-machines.md)

## Proof depends on

- [The history language is regular](regularity-of-the-history-language.md)

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: Lemma 2 in Section 3 and the construction of the machine $M_{na}$ in its proof, which the lemma also states for $\mathrm{DCM}(2, 1)$ and for the variants marked with a new letter at both ends.
