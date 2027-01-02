# A faulty step shows in a window of five letters

A word of the history language whose steps are not all correct carries, at some position, a fault that five neighbouring letters of two consecutive configurations already reveal.

**Lemma.** Let $T$, $L_{na}$ and $L_{na}(p)$ be as in [computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md). Then

$$
\bigcup_{p \ge 1} L_{na}(p) = L_{na} .
$$

Each $L_{na}(p)$ lies in $L_{na}$ by its definition. For the other inclusion take $w \in L_{na}$ and an $i$ with $ID_{i+1}$ not the configuration $Z$ reaches from $ID_i$ in one step. If no transition is defined, the state and scanned symbol already witness the fault. Otherwise the state of $ID_i$ and the letter it scans determine the transition $Z$ applies, hence the next state, written letter and head displacement; the old head position and tape-end data determine the new position and any length change. So the successor and $ID_{i+1}$ differ at some letter or in their length, and what stands around that letter in $ID_i$ and in $ID_{i+1}$, read with the two states and the letter following each, already shows the difference. Taking for $p$ the position in $w$ of the letter of $ID_i$ at the first index where the two differ, or of the last letter of $ID_i$ if that index lies beyond its end, puts $w$ in $L_{na}(p)$. In the second case the window there either sees a letter of $ID_{i+1}$ where the successor, at most one letter longer than $ID_i$, has none, or the successor is one letter longer; then the last letter of $ID_i$ is its state, which lies in the window and fixes the successor's letters there.

## Depends on

- [Computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md)

## Proof depends on

None.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: in Section 3, the argument that a step which is not valid is detectable from the state of $ID_i$, the letter it scans and a bounded window, the definition of $L_{na}(p)$ it leads to, and the identity $\bigcup_{p \ge 1} L_{na}(p) = L_{na}$ stated after it.
