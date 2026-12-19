# The hard tally language hypothesis

Hitchcock and Pavan’s **Hypothesis H** is the following proposition: there exist a real $\varepsilon>0$ and a language $T\subseteq\{0\}^*$ in $\mathrm{NP}$ such that

$$
T\notin\mathrm{DTIME}\!\left(2^{n^{\varepsilon}}\right).
$$

Here $n$ is the input length. A tally language can contain only strings $0^n$; it need not contain one at every length.

## Depends on

- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [Deterministic time classes on multi-tape machines](../../../complexity-classes/time-and-space-classes-on-multi-tape-machines/dtime.md)

## Proof depends on

None.

## Sources

- J. M. Hitchcock and A. Pavan, [“On the NP-Completeness of the Minimum Circuit Size Problem”](https://doi.org/10.4230/LIPIcs.FSTTCS.2015.236), FSTTCS 2015, Section 4, “Hypothesis H”, p. 242.
