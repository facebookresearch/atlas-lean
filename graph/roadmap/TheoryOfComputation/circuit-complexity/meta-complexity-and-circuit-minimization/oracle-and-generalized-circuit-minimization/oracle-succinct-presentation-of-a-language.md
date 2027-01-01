# Oracle-succinct presentation of a language

Fix languages $B,L\subseteq\{0,1\}^*$. For a Boolean circuit $C$ with $m$ input bits, one output and oracle gates querying $B$, let $\mathrm{tt}^B(C)$ list its $2^m$ output bits in lexicographic order of the input assignments. The $B$-succinct version of $L$ is the language of circuit descriptions

$$B\text{-}\mathrm{succ}.L=\{C:\mathrm{tt}^B(C)\in L\}.$$

For an ordinary Boolean circuit the corresponding definition is $\mathrm{succ}.L=\{C:\mathrm{tt}(C)\in L\}$. The truth table represents the whole word tested for membership in $L$.

## Depends on

- [Oracle circuits and local circuit classes](../../hardness-magnification/oracle-circuits-and-local-circuit-classes.md)
- [Truth Table](../../minimum-circuit-size-problem/truth-table.md)

## Proof depends on

None.

## Sources

- Eric Allender, Dhiraj Holden and Valentine Kabanets, *The Minimum Oracle Circuit Size Problem*, STACS 2015, LIPIcs 30, §2.1, Definitions 4 and 5, p. 26, <https://drops.dagstuhl.de/storage/00lipics/lipics-vol030-stacs2015/LIPIcs.STACS.2015.21/LIPIcs.STACS.2015.21.pdf>.
