# The tally time hierarchy used in the EXP separation

There is a tally language $U\subseteq\{0\}^*$ in $\mathrm{EXP}$ but not in $\mathrm{DTIME}(2^n)$, where $n$ is the unary input length. Hitchcock and Pavan use this separation in the case where Hypothesis H fails.

## Expansion

Supply the time-hierarchy argument with a tally witness $U\subseteq\{0\}^*$. Its bounds must place $U$ in $\mathrm{EXP}$ while keeping $U$ outside $\mathrm{DTIME}(2^n)$. A separation witnessed only by an unrestricted binary language does not specify the tally witness used here.

## Depends on

- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [Deterministic time classes on multi-tape machines](../../../complexity-classes/time-and-space-classes-on-multi-tape-machines/dtime.md)

## Proof depends on

None.

## Sources

- J. M. Hitchcock and A. Pavan, [“On the NP-Completeness of the Minimum Circuit Size Problem”](https://doi.org/10.4230/LIPIcs.FSTTCS.2015.236), FSTTCS 2015, proof of Corollary 4.2, first case, p. 243.
- S. Hirahara and O. Watanabe, [“Limits of Minimum Circuit Size Problem as Oracle”](https://doi.org/10.4230/LIPIcs.CCC.2016.18), CCC 2016, proof of Theorem 1.4, p. 18:16 (unary time hierarchy).
