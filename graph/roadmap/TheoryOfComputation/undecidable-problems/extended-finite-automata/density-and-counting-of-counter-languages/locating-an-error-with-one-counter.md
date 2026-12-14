# Locating a faulty step with one counter

It remains open here whether a machine told where to look can always check the fault with one counter and three reversals.

**Proposed lemma.** Let $\Sigma$, $T$ and $L_{na}(p)$ be as in [computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md), and let $\%$ be a letter outside $\Sigma$. The language

$$
\bigcup_{p \ge 1} \%^p L_{na}(p)
$$

lies in $\mathrm{DCM}(1, 3)$: some deterministic one-way counter machine whose single counter reverses at most three times accepts it, in the notation of [reversal-bounded counter machines](reversal-bounded-counter-machines.md).

This construction is unresolved: on odd blocks the position reached can differ from the required one by an unbounded offset. The proposed machine reads the block $\%^p$ and adds $p$ to its counter, then decrements the counter by one for each further letter read, so that it stands at the $p$-th letter of the input when the counter reaches zero, and checks that this letter lies in the block of some $ID_i$, at the $j$-th letter of $ID_i$. It moves right to the separator that closes that block, incrementing the counter, and then decrements the counter while moving along the next block, which is written in the direction opposite to the block of $ID_i$, so that it stops at the letter of $ID_{i+1}$ lying at the same distance from the separator, when that position exists; a shorter $ID_{i+1}$ need not have one. There it inspects the letters around that position, the two states and the letter following each of them, and accepts when they imply that $ID_{i+1}$ is not the configuration $Z$ reaches from $ID_i$ in one step. A finite-state check run alongside confirms that the input after $\%^p$ lies in $T$. The counter goes up, down, up and down, which is three reversals.

## Depends on

- [Computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md)
- [Reversal-bounded counter machines](reversal-bounded-counter-machines.md)

## Proof depends on

- [The history language is regular](regularity-of-the-history-language.md)

## Expansion

When that position exists, the letter of $ID_{i+1}$ that the machine reaches is the one at the same distance from the separator as the $j$-th letter of $ID_i$, while $L_{na}(p)$ names the positions $j-2, \ldots, j+2$ of $ID_{i+1}$ counted from the start of $ID_{i+1}$. For even $i$ the block of $ID_i$ is reversed and that of $ID_{i+1}$ is not, so the distance from the separator is the index counted from the start in both, and the machine reaches the letters $L_{na}(p)$ names, as far as they exist. For odd $i$ it reaches, when that position exists, the letter at index $|ID_{i+1}| - |ID_i| + j$ of $ID_{i+1}$, up to a fixed offset, which is the named one only when the two configurations have the same length, or differ by that offset. A step of $Z$ changes a length by at most one, but the configurations between the first and the last of a word of $T$ are arbitrary, and those are the words $L_{na}$ is about. A good expansion gives a machine of this class that reaches the letters $L_{na}(p)$ names, shows that the source's machine accepts this language all the same, or finds a reading of $L_{na}(p)$ that the source's machine decides and that keeps $\bigcup_{p \ge 1} L_{na}(p) = L_{na}$ and the use made of the lemma in the undecidability proof. Issue 52855 of this repository records the question.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: Lemma 2 in Section 3 and the construction of the machine $M_{na}$ in its proof, which the lemma also states for $\mathrm{DCM}(2, 1)$ and for the variants marked with a new letter at both ends.
