# Faulty histories and halting

Every word shaped like a halting computation of the fixed machine has a wrong step exactly when the machine does not halt.

**Lemma.** Let $Z$, $d$, $\Sigma$, $T$ and $L_{na}$ be as in [computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md). Then $T \subseteq L_{na}$ if and only if $Z$ does not halt on $a^d$. Equivalently, $L_{na} \cup \overline{T} = \Sigma^*$, the complement taken in $\Sigma^*$.

A word of $T$ lies outside $L_{na}$ exactly when each of its configurations follows from the one before it by a step of $Z$. Such a word begins with the initial configuration of $Z$ on $a^d$ and ends with the halting configuration, so it is a halting computation of $Z$ on $a^d$; conversely a halting computation of $Z$ on $a^d$, written with its even-numbered configurations reversed, is such a word. So $T \setminus L_{na}$ is empty precisely when $Z$ does not halt on $a^d$.

## Depends on

- [Computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md)

## Proof depends on

None.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: Lemma 1 in Section 3 with its proof, stated there for $L_d = L_{na} \cup \overline{T}$.
