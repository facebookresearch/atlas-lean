# Majority is not in AC0[p] for an odd prime

Fix an odd prime $p$. For $x\in\{0,1\}^n$, let $\mathrm{MAJ}_n(x)=1$ if and only if $2\,\mathrm{wt}(x)\ge n$, where $\mathrm{wt}(x)$ counts the ones in $x$. No non-uniform family of constant-depth, polynomial-size circuits over AND, OR, NOT and unbounded fan-in $\mathrm{MOD}_p$ gates computes these majority functions at all input lengths.

## Depends on

- [Hamming weight](../../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/symmetrization-and-the-approximate-degree-of-par/hamming-weight.md)
- [Circuits with gates of modulus $p$](../../../../complexity-classes/time-and-space-complexity-classes/ac0-mod.md)

## Proof depends on

- [Parity has a small DNF of majorities](parity-by-majorities.md)
- [Smolensky's lower bound for distinct prime moduli](../../../constant-depth-circuit-lower-bounds/smolensky-s-theorem-mod-q-is-not-in-ac0-p.md)

## Sources

- R. Ryan Williams, [*Lower bounds for AC0 with PARITY gates*](https://people.csail.mit.edu/rrw/cs294-2018/ac0-parity2.txt), CS294-152, October 15 and 22, 2018, opening definition of majority and statement of Smolensky's theorem.
- Alexander Golovnev et al., [*AC0[p] Lower Bounds against MCSP via the Coin Problem*](https://doi.org/10.4230/LIPIcs.ICALP.2019.66), ICALP 2019, §2, after Theorem 2.5 (majority lower bound for every fixed prime).
